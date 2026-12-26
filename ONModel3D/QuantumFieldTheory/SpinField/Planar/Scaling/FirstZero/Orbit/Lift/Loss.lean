module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Lift.Pick
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.Loss
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Select
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Unit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Cost
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Transfer.Average
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Diagonal

/-! The reciprocal price normalizes every mark in the shell before
the radius shrinks. The reflected loss is a fixed entry of the
resulting uniformly bounded table. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Lift

open Collision Filter
open Lower (edge zone zone_ne)
open Vertical (weighted weightedAt weighted_edge_at loss)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {Γ : Ring.Gauge}

theorem weighted_unit_at (q : Cycle) (h : SampleAt ν S z μ Γ q.main) :
    Tendsto (fun p => edge ν z p.1.2 (weightedAt Γ p)) (sample q 0) (𝓝 1) := by
  refine tendsto_iff_forall_eventually_mem.mpr fun s hs =>
    sample_iff.mpr (eventually_curry_iff.mpr ?_)
  filter_upwards [q.radial_pos] with r hr
  refine eventual_uniform q.main (S := fun a => (zone 0 r).sites a.2)
    (H := fun a i => edge ν z a (weightedAt Γ ((r,a),i)) ∈ s) fun i hi => ?_
  obtain ⟨x,hx,ht⟩ := Layers.zone_compact q.main hr hi
  filter_upwards [(Layers.edge_atom_at h ht (zone_ne hr hx)).eventually hs] with a ha
  rw [weighted_edge_at ν z Γ ((r,a),i a)]
  exact ha

theorem loss_bound_at {q : Cycle} (h : SelectedAt ν S z μ Γ q) {c : ℝ} (hc : 0 < c) (i : ℕ) :
    ∃ M : ℝ, ∀ᶠ p in sample q 0, |loss ν z c p.1.2 i (weightedAt Γ p)| ≤ M := by
  have he := (weighted_thin_at q h.control).edges_at h.toSampleAt hc
    (weighted_unit_at q h.toSampleAt)
  obtain ⟨M,hM⟩ := he.entry_bound i 1 i 1
  refine ⟨M,hM.mono fun p hp => ?_⟩
  rw [Lower.direct, Descent.entry_front h.free] at hp
  exact hp

theorem weighted_unit (q : Cycle) (h : Sample ν S z μ Δ q.main) :
    Tendsto (fun p => edge ν z p.1.2 (weighted Δ p)) (sample q Δ) (𝓝 1) := by
  rw [← Vertical.weighted_power, show sample q Δ = sample q 0 from rfl]
  exact weighted_unit_at q h.general

theorem loss_bound {q : Cycle} (h : Selected ν S z μ Δ q) {c : ℝ} (hc : 0 < c) (i : ℕ) :
    ∃ M : ℝ, ∀ᶠ p in sample q Δ, |loss ν z c p.1.2 i (weighted Δ p)| ≤ M := by
  rw [← Vertical.weighted_power, show sample q Δ = sample q 0 from rfl]
  exact loss_bound_at h.general hc i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Lift
