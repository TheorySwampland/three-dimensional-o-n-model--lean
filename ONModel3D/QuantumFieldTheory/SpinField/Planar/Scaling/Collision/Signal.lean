module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Degree
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Map
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Linear.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Zone
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Defect.Strict

/-! A degree of at least two would force a uniform positive response
on a pair of disjoint windows. The small-dose comparison forces that
same response to tend to zero. No square integrability at the candidate
endpoint is used. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Filter
open Collision.Ring (avg avg_mono avg_const)
open Collision.Probe (apply read readMap)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Δ : ℝ} {b : ℕ → ℝ} {k : ℕ}

private theorem average_lower (W : Peak.Windows) (n : ℕ) (F : Projection.Reading)
    (c : ℝ) (hc : ∀ i ∈ W.first.sites n, ∀ j ∈ W.second.sites n,
      c ≤ Probe.mark (Probe.mark F i) j [] []) : c ≤ read W n (apply W n F) := by
  have he : read W n (apply W n F) = avg n W.f W.r (fun i => read W n (Probe.mark F i)) :=
    Probe.map_avg (readMap W n) n W.f W.r (Probe.mark F)
  rw [he]
  refine (avg_const n W.f W.r c).symm.trans_le (avg_mono fun i hi => ?_)
  exact (avg_const n W.g W.r c).symm.trans_le (avg_mono (hc i hi))

theorem Input.no_highest_pair (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hb : CollisionLaw μ Δ b) (hd : Terminal.Degree b (k+2)) : False := by
  obtain ⟨s,hs⟩ := Projection.proper k
  obtain ⟨W,B,hw⟩ := Peak.exists_strong (by linarith only [h.lower] : 0 < Δ)
    (hd.positive _ le_rfl) (by omega : 2 ≤ k+2)
  have hp := Signal.uniform h hg hu hb hd hs.1.ne' hw
  have he := Signal.decay h hg hu hb hd hs W
  obtain ⟨p,hl,hr⟩ := (hp.and (he.eventually_lt_const (half_pos (Signal.scale_pos k)))).exists
  exact hr.not_ge (average_lower W p.2.2 (Signal.endpoint ν z Δ k s p.1 p.2) _ hl)

theorem Input.double (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) : DoubleCollision μ := by
  obtain ⟨b,hb,_⟩ := h.strict_collisionLaw hu
  obtain ⟨d,hd⟩ := h.finite_degree hg hu hb
  match d with
  | 0 => exact (Nat.lt_irrefl 0 hd.pos).elim
  | 1 => exact hd.double hb
  | k+2 => exact (h.no_highest_pair hg hu hb hd).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
