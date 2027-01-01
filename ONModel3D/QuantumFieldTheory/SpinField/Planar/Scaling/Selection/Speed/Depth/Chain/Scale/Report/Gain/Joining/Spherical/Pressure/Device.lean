module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Sample

/-! Only large depths are needed. Trivial readings complete the
actual grid family at the other depths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure

open Reference Reference.Tuning Filter Finset Real
open scoped Topology Classical
open Critical
variable {I X : Type} [Fintype I] [MetricSpace X] {a : Schedule} {R : Mesh I X}
    {d τ : ℝ} {N : ℕ} {Q : FieldLaw 2} {M : SpinTest 2 → ℝ}
    {p : Seminorm ℝ (SpinTest 2)}

open Atlas (Resolution Instrument Device Space)
open Letter.Packet.Field.Plane (mirrorTest)
variable {s : Resolution} {O : Instrument s I}

namespace Sample

variable (Y : ∀ N, Sample O N)

def device : Device s I where
  toInstrument := O
  a N := (Y N).b
  weight N := (Y N).pair
  bound N := (Y N).bound

def mesh : Mesh I Atlas.Space :=
  (device Y).mesh (fun N => (Y N).L) (fun N => (Y N).support) (fun N => (Y N).reflect)

theorem calibration (hd : a.d₀ ≤ d) (hp : Continuous p)
    (hy : ∀ᶠ N in atTop, (Y N).Fits a Q p d τ M) :
    (∃ L : Tilt.Calibration ((mesh Y).trial Q) p M, L.C = a.ceiling) ∧
      (mesh Y).Decay p a.D τ :=
  calibrate hd hp hy

end Sample

theorem assemble (hd : a.d₀ ≤ d) (hp : Continuous p)
    (h : ∀ᶠ N in atTop, ∃ x : Sample O N, x.Fits a Q p d τ M) :
    ∃ Y : ∀ N, Sample O N,
      (∃ L : Tilt.Calibration ((Sample.mesh Y).trial Q) p M, L.C = a.ceiling) ∧
        (Sample.mesh Y).Decay p a.D τ := by
  classical
  let Y (N : ℕ) : Sample O N :=
    if h : ∃ x : Sample O N, x.Fits a Q p d τ M then h.choose else Sample.zero O N
  refine ⟨Y,Sample.calibration Y hd hp ?_⟩
  filter_upwards [h] with N hN
  unfold Y
  rw [dite_eq_left hN]
  exact hN.choose_spec

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
