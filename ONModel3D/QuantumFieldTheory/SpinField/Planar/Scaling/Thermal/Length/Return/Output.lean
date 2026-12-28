module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Output.Conclusion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Output.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Output.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Folded
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Weight

/-! Simultaneous positive marked response and vanishing average on the
outgoing return rule out a highest charge of degree at least two.
Reflection then propagates the zero at unit distance. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Collision
open FirstZero.Orbit (Cycle unitReading)
open Collision.Ring (Gauge)

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Γ : Gauge} {q : Cycle} {k : ℕ}

theorem SelectedAt.no_highest_pair (h : SelectedAt ν S z μ Γ q)
    (hb : BoxBound ν z Γ) (hd : Terminal.Degree (unitReading μ) (k+2)) : False := by
  obtain ⟨s,hs⟩ := Projection.proper k
  obtain ⟨W,B,hw⟩ := h.control.strong (hd.positive _ le_rfl) (by omega : 2 ≤ k+2)
  exact Output.contradiction W (Output.uniform_at h hd hs.1.ne' hw)
    (Output.decay_at h hb hd hs W)

theorem SelectedAt.zero_two (h : SelectedAt ν S z μ Γ q) (hb : BoxBound ν z Γ) :
    unitReading μ 2 = 0 := by
  obtain ⟨d,hd⟩ := h.finite_degree
  match d with
  | 0 => exact (Nat.lt_irrefl 0 hd.pos).elim
  | 1 => exact hd.zero 2 (by decide)
  | k+2 => exact (h.no_highest_pair hb hd).elim

theorem SelectedAt.double (h : SelectedAt ν S z μ Γ q) (hb : BoxBound ν z Γ) :
    DoubleCollision μ :=
  h.toSnapshot.double (h.zero_two hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
