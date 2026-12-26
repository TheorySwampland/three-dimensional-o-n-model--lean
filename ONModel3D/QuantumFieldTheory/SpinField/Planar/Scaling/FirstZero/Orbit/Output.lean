module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Choose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Folded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Output.Decay
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Output.Uniform
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal

/-! At a hypothetical highest charge at least two, average the positive
marked signal and compare with the small-dose limit on the same return. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit

open Collision Filter
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Δ : ℝ} {q : Cycle} {k : ℕ}

variable {Γ : Ring.Gauge}

theorem SelectedAt.no_highest_pair (h : SelectedAt ν S z μ Γ q)
    (hb : Ring.BoxBound ν z Γ)
    (hd : Terminal.Degree (unitReading μ) (k+2)) : False := by
  obtain ⟨s,hs⟩ := Projection.proper k
  obtain ⟨W,B,hw⟩ := Peak.exists_strong_at h.control
    (hd.positive _ le_rfl) (by omega : 2 ≤ k+2)
  have hp := Output.uniform_at h hd hs.1.ne' hw
  have he := Output.decay_at h hb hd hs W
  obtain ⟨p,hl,hr⟩ := (hp.and (he.eventually_lt_const (half_pos (Signal.scale_pos k)))).exists
  exact hr.not_ge (Collision.average_lower W p.2.2 (Signal.endpointAt ν z Γ k s p.1 p.2) _ hl)

/-- On a returning sample with the lattice box bound, only the
unit charge can survive same-sign collision at unit separation. -/
theorem SelectedAt.zero_two (h : SelectedAt ν S z μ Γ q) (hb : Ring.BoxBound ν z Γ) :
    unitReading μ 2 = 0 := by
  obtain ⟨d,hd⟩ := h.finite_degree
  match d with
  | 0 => exact (Nat.lt_irrefl 0 hd.pos).elim
  | 1 => exact hd.zero 2 (by decide)
  | k+2 => exact (h.no_highest_pair hb hd).elim

theorem SelectedAt.double (h : SelectedAt ν S z μ Γ q) (hb : Ring.BoxBound ν z Γ) :
    DoubleCollision μ :=
  h.toSnapshot.double (h.zero_two hb)

theorem Selected.no_highest_pair (h : Selected ν S z μ Δ q)
    (hd : Terminal.Degree (unitReading μ) (k+2)) : False :=
  h.general.no_highest_pair (Ring.box_bound h.toRegular) hd

theorem Selected.double (h : Selected ν S z μ Δ q) : DoubleCollision μ :=
  h.general.double (Ring.box_bound h.toRegular)

theorem Selected.square_zero (h : Selected ν S z μ Δ q) : SquareZero μ :=
  h.toSample.square_zero h.double

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
