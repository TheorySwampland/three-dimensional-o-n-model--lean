module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Choose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Folded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Side
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Output.Decay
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

theorem Selected.no_highest_pair (h : Selected ν S z μ Δ q)
    (hd : Terminal.Degree (unitReading μ) (k+2)) : False := by
  obtain ⟨s,hs⟩ := Projection.proper k
  obtain ⟨W,B,hw⟩ := Peak.exists_strong (by linarith only [h.lower] : 0 < Δ)
    (hd.positive _ le_rfl) (by omega : 2 ≤ k+2)
  have hp := Output.uniform h hd hs.1.ne' hw
  have he := Output.decay h hd hs W
  obtain ⟨p,hl,hr⟩ := (hp.and (he.eventually_lt_const (half_pos (Signal.scale_pos k)))).exists
  exact hr.not_ge (Collision.average_lower W p.2.2 (Signal.endpoint ν z Δ k s p.1 p.2) _ hl)

theorem Selected.double (h : Selected ν S z μ Δ q) : DoubleCollision μ := by
  obtain ⟨d,hd⟩ := h.finite_degree
  match d with
  | 0 => exact (Nat.lt_irrefl 0 hd.pos).elim
  | 1 => exact h.toSample.double (hd.zero 2 (by decide))
  | k+2 => exact (h.no_highest_pair hd).elim

theorem Selected.square_zero (h : Selected ν S z μ Δ q) : SquareZero μ :=
  h.toSample.square_zero h.double

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
