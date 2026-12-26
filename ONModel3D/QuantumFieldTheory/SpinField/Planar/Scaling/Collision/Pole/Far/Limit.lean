module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Far.Limit.Moving

/-! A single threshold on the remote radius works for every bounded
positive packet. In particular, the additional leg can depend on
both the mesh and the splitting width. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole

open Filter QFTInfra.Foundation
open Cloud (Stage cluster cluster_le Packet points coeff)
open Replica.Free (Dose)
open Collision.Ring (factor)
open List (replicate)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {b : ℕ → ℝ}

private theorem packet_close (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hb : CollisionLaw μ Δ b) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ {X : List (Point 2)} {P : Stage → List Dose},
      X.length = k → (∀ x ∈ X, ‖x‖ ≤ 1) → Packet (cluster : Filter Stage) P X →
      |coeff ν z P (points (replicate k (remote R))) / factor Δ R ^ k - b k| ≤ ε := by
  have ha : axis 1 ≠ 0 := norm_pos_iff.mp ((axis_norm 1).trans_gt zero_lt_one)
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    Cloud.estimate_far h hb k ha ((1/2 : ℝ) • tip) 1 hε] with R hR hr X P hk hX hP
  have hn (x : Point 2) (hx : x ∈ replicate k (remote R)) :
      dist x ((1/2 : ℝ) • tip + R • axis 1) ≤ 1 := by
    rw [List.eq_of_mem_replicate hx, remote, dist_self]
    exact zero_le_one
  have he := hr X (replicate k (remote R)) hk List.length_replicate hX hn
  rw [axis_kernel, one_pow, mul_one] at he
  have hf := pow_pos (Ring.factor_pos Δ (by linarith only [hR] : 0 < R)) k
  rw [div_sub' hf.ne', abs_div, abs_of_pos hf, div_le_iff₀ hf, mul_comm ε]
  exact he.coeff_le h hg hP ((Cloud.packet_points _).mono cluster_le)
    (disjoint_remote hX k hR) (mul_pos hf hε).le

theorem tendsto_pure (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hb : CollisionLaw μ Δ b) (k : ℕ) :
    Tendsto (Pole.pure ν z Δ k) atTop (𝓝 (b k)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [packet_close h hg hb k (half_pos hε)] with R hr
  rw [Real.dist_eq]
  exact (hr List.length_replicate (tip_bound k)
    ((Cloud.packet_points _).mono cluster_le)).trans_lt (half_lt_self hε)

theorem joined_close (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hb : CollisionLaw μ Δ b) (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ {p : Stage → Site},
      Moving p → |joined ν z Δ j R p - b (j+1)| ≤ ε := by
  filter_upwards [packet_close h hg hb (j+1) hε] with R hr p hp
  obtain ⟨x,hx,hP⟩ := hp.packet j
  exact hr (by rw [List.length_cons, List.length_replicate]) (cons_tip_bound hx j) hP

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole
