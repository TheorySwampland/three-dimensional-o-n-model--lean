module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Lift.Pick
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.Loss
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Select
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Diagonal

/-! The loss term has a bounded reflected square because the
weighted atom is thin and its edge converges to one. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Lift

open Collision Filter
open FirstZero.Orbit (Cycle eventual_uniform)
open Lower (edge zone zone_ne)
open Vertical (weightedAt weighted_edge_at loss)
open scoped Topology

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Γ : Ring.Gauge}

theorem weighted_unit_at (q : Cycle) (h : SampleAt ν S z μ Γ q.main) :
    Tendsto (fun p => edge (ν p.1.2.2) z p.1.2 (weightedAt Γ p)) (sample q 0) (𝓝 1) := by
  refine tendsto_iff_forall_eventually_mem.mpr fun s hs =>
    sample_iff.mpr (eventually_curry_iff.mpr ?_)
  filter_upwards [q.radial_pos] with r hr
  refine eventual_uniform q.main (S := fun a => (zone 0 r).sites a.2)
    (H := fun a i => edge (ν a.2) z a (weightedAt Γ ((r,a),i)) ∈ s) fun i hi => ?_
  obtain ⟨x,hx,ht⟩ := FirstZero.Orbit.Layers.zone_compact q.main hr hi
  filter_upwards [(Layers.edge_atom_at h ht (zone_ne hr hx)).eventually hs] with a ha
  rw [weighted_edge_at (ν a.2) z Γ ((r,a),i a)]
  exact ha

theorem loss_bound_at {q : Cycle} (h : SelectedAt ν S z μ Γ q) {c : ℝ} (hc : 0 < c) (i : ℕ) :
    ∃ M : ℝ, ∀ᶠ p in sample q 0, |loss (ν p.1.2.2) z c p.1.2 i (weightedAt Γ p)| ≤ M := by
  have he := Layers.Thin.edges_at (weighted_thin_at q h.control) h.toSampleAt hc
    (weighted_unit_at q h.toSampleAt)
  obtain ⟨M,hM⟩ := he.entry_bound i 1 i 1
  refine ⟨M,hM.mono fun p hp => ?_⟩
  rw [Lower.direct, Active.entry_front (h.free p.1.2.2)] at hp
  exact hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Lift
