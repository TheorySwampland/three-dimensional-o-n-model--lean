module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Output.Price
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Flow.Rate

/-! The highest charge determines a common exponent on both ends of
the marked response. The small-dose comparison then gives decay in the
iterated limit on this one path of free states. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Output

open Collision Filter
open FirstZero.Orbit (Cycle unitReading)
open scoped Topology

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Γ : Ring.Gauge} {q : Cycle} {k : ℕ} {s : ℝ}

theorem decay_at (h : SelectedAt ν S z μ Γ q) (hb : Return.BoxBound ν z Γ)
    (hd : Terminal.Degree (unitReading μ) (k+2))
    (hs : Projection.Proper k s) (W : Peak.Windows) :
    Tendsto (fun p => Probe.read W p.2.2 (Probe.apply W p.2.2
      (Signal.endpointAt (ν p.2.2) z Γ k s p.1 p.2))) (limit q) (𝓝 0) := by
  have hx := Flow.origin_rates_at h
  have hy := Flow.tip_rates_at h hd
  have he := Flow.slope_degree_at h hd
  rw [← hs.2.2] at he
  rw [he] at hx hy
  exact decay_of_rates_at h hb hd hs hx hy W

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Output
