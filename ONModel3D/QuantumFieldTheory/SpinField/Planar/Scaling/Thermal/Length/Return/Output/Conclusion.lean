module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Output.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Travel.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal.Uniform
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak.Window
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal

/-! The two probe windows depend only on the continuum radial reading.
At each stage the average of the marked signal is compared to the
unmarked response using precisely that stage's spin state. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Collision Filter
open FirstZero.Orbit (Cycle unitReading)
open Collision.Ring (Gauge)
open scoped Topology

variable {ν : Path} {z : UnitFn} {Γ : Gauge} {k : ℕ} {s : ℝ} {q : Cycle}

theorem Control.strong (h : Control ν z Γ) {b : ℝ} {d : ℕ} (hb : 0 < b) (hd : 2 ≤ d) :
    ∃ (W : Peak.Windows) (B : ℝ), Peak.StrongAt W Γ b B d :=
  Peak.strong_of_radial h.decrease h.singular hb hd

theorem Output.contradiction (W : Peak.Windows)
    (hp : ∀ᶠ p in limit q, ∀ i ∈ W.first.sites p.2.2, ∀ j ∈ W.second.sites p.2.2,
      Signal.scale k/2 ≤ Signal.pairAt (ν p.2.2) z Γ k s p.1 p.2 i j)
    (he : Tendsto (fun p => Probe.read W p.2.2 (Probe.apply W p.2.2
      (Signal.endpointAt (ν p.2.2) z Γ k s p.1 p.2))) (limit q) (𝓝 0)) :
    False := by
  obtain ⟨p,hl,hr⟩ := (hp.and (he.eventually_lt_const (half_pos (Signal.scale_pos k)))).exists
  exact hr.not_ge (Collision.average_lower W p.2.2
    (Signal.endpointAt (ν p.2.2) z Γ k s p.1 p.2) _ hl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
