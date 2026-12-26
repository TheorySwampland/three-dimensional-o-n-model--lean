module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Far.Eval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Far
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Joint

/-! Along the selected outward return the two remote clusters recover
the unit reading. The same event covers every bounded positive packet,
including one moving atom chosen after fixing the remote radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg

open Collision Filter QFTInfra.Foundation
open Cloud (Stage Packet points)
open Replica.Free (Dose)
open Pole (axis tip remote tip_bound cons_tip_bound disjoint_remote)
open List (replicate)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Γ : Ring.Gauge} {Δ : ℝ} {q : Cycle}

private theorem packet_close_at (h : SelectedAt ν S z μ Γ q) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in q.far, ∀ {X : List (Point 2)} {P : Stage → List Dose},
      X.length = k → (∀ x ∈ X, ‖x‖ ≤ 1) → Packet (stage q.main : Filter Stage) P X →
      |coeff q.main ν z P (points (replicate k (remote R))) / Γ.radial R ^ k -
        unitReading μ k| ≤ ε := by
  filter_upwards [(eventually_ge_atTop (2 : ℝ)).filter_mono q.far_le,
    estimate_far_at h k ((1/2 : ℝ) • tip) 1 hε] with R hR hr X P hk hX hP
  have hn (x : Point 2) (hx : x ∈ replicate k (remote R)) :
      dist x ((1/2 : ℝ) • tip + R • axis 1) ≤ 1 := by
    rw [List.eq_of_mem_replicate hx, remote, dist_self]
    exact zero_le_one
  have he := hr X (replicate k (remote R)) hk List.length_replicate hX hn
  have hf := pow_pos (Γ.positive (by linarith only [hR] : 0 < R)) k
  rw [div_sub' hf.ne', abs_div, abs_of_pos hf, div_le_iff₀ hf, mul_comm ε]
  exact he.coeff_le_on h.toSnapshot hP ((Cloud.packet_points _).mono (cluster_le q.main))
    (disjoint_remote hX k hR) (mul_pos hf hε).le

theorem tendsto_pure_at (h : SelectedAt ν S z μ Γ q) (k : ℕ) :
    Tendsto (Leg.pureAt q.main ν z Γ k) q.far (𝓝 (unitReading μ k)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [packet_close_at h k (half_pos hε)] with R hr
  rw [Real.dist_eq]
  exact (hr List.length_replicate (tip_bound k)
    ((Cloud.packet_points _).mono (cluster_le q.main))).trans_lt (half_lt_self hε)

theorem joined_close_at (h : SelectedAt ν S z μ Γ q) (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in q.far, ∀ {p : Stage → Site}, Moving q.main p →
      |joinedAt q.main ν z Γ j R p - unitReading μ (j+1)| ≤ ε := by
  filter_upwards [packet_close_at h (j+1) hε] with R hr p hp
  obtain ⟨x,hx,hP⟩ := hp.packet j
  exact hr (by rw [List.length_cons, List.length_replicate]) (cons_tip_bound hx j) hP

theorem tendsto_pure (h : Selected ν S z μ Δ q) (k : ℕ) :
    Tendsto (Leg.pure q.main ν z Δ k) q.far (𝓝 (unitReading μ k)) :=
  tendsto_pure_at h.general k

theorem joined_close (h : Selected ν S z μ Δ q) (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in q.far, ∀ {p : Stage → Site}, Moving q.main p →
      |joined q.main ν z Δ j R p - unitReading μ (j+1)| ≤ ε :=
  joined_close_at h.general j hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg
