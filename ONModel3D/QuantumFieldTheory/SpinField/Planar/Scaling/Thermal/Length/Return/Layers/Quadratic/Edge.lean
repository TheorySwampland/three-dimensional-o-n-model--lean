module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Quadratic

/-! The two diagonal bounds come from direct entries on the very same
meshes as the reflected square. Only the finite averaging identity
is independent of the underlying path of states. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers

open Collision Filter
open FirstZero.Orbit (Cycle)
open Lower (shortAt mixAt Edges direct reverse image contact cross)

export FirstZero.Orbit.Layers (mix_limit_at)

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {q : Cycle} {Γ : Ring.Gauge} {c : ℝ}

theorem short_edges_at (h : SelectedAt ν S z μ Γ q) (hp : 0 < c) :
    Edges q.phase (fun p => direct (ν p.2.2) z c p.2 (shortAt Γ p.1 p.2))
      (fun p => reverse (ν p.2.2) z c p.2 (shortAt Γ p.1 p.2)) (Γ.kernel 0 (image c)) :=
  Thin.edges_at (short_thin_at q h.control) h.toSampleAt hp (short_unit_at h)

theorem mix_edges_at (h : SelectedAt ν S z μ Γ q) (hp : 0 < c) :
    Edges q.spread (fun p => direct (ν p.2.2) z c p.2 (mixAt Γ p.1 p.2))
      (fun p => reverse (ν p.2.2) z c p.2 (mixAt Γ p.1 p.2)) (Γ.kernel 0 (image c)) :=
  Thin.edges_at (mix_thin_at q h.control) h.toSampleAt hp (mix_unit_at h)

theorem contact_bound_at (h : SelectedAt ν S z μ Γ q) :
    ∃ M : ℝ, ∀ᶠ p in q.phase,
      |contact (ν p.2.2) z p.2 (shortAt Γ p.1 p.2) (shortAt Γ p.1 p.2)| ≤ M := by
  simpa only [Lower.direct_contact] using
    (short_edges_at h zero_lt_one).entry_bound 2 0 0 2

theorem cross_bound_at (h : SelectedAt ν S z μ Γ q) (hp : 0 < c) :
    ∃ M : ℝ, ∀ᶠ p in q.phase,
      |cross (ν p.2.2) z c p.2 (shortAt Γ p.1 p.2) (shortAt Γ p.1 p.2)| ≤ M := by
  simpa only [Lower.direct_cross_at] using (short_edges_at h hp).entry_bound 2 1 2 1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers
