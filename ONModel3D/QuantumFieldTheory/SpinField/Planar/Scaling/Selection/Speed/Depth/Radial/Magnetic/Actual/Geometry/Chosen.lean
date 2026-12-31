module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Run.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Running.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Track
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Trajectory.Local

/-! One physical time window, its initial position and a compatible
spatial radius. All subsequent moving probes use the same window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Geometry

open Filter MeasureTheory Reference Asymptotics
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report (Track layers)
open Chain.Scale.Report.Gain.Temporal (Realized)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Spans)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Meet (PositiveScale window depth)
open Meet.Weight (actual)
open Real (exp)
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m L N : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {ε κ : ℝ}
    {l₀ l : Filter ℕ} {w J α : ℕ → ℝ} {y : ℕ → Letters A} {v : Letters A}
    {R S a : ℕ → ℕ}

structure Chosen (ν : ProbabilityMeasure (SpinConfiguration 2)) (hc : Meet.Mixing.Interior K)
    (ε κ : ℝ) (L : ℕ) (l₀ : Filter ℕ) (w : ℕ → ℝ) (y : ℕ → Letters A)
    (N : ℕ) (R S a : ℕ → ℕ) : Prop where
  positions : ∀ᶠ s in l₀, a s + (R s+1) = s
  hr : Tendsto R l₀ atTop
  hs : Tendsto S l₀ atTop
  floor : ∀ s, N ≤ S s
  spans : Spans l₀ l₀ a R
  large : ∀ᶠ s in l₀, R s+2*N+4 ≤ S s ∧ 2*R s ≤ S s ∧ exp (2*R s) ≤ 1+(S s:ℝ)
  windows : Interior.Windows l₀ ν hc (fun s => chain y (a s)) κ ε L R
  room : window w =o[l₀] fun s => (R s:ℝ)
  buffer : ∀ T : ℕ, ∀ᶠ s in l₀, ∀ j : ℤ, j.natAbs ≤ depth w T s →
    depth w T s ≤ R (move j s)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Geometry
end
