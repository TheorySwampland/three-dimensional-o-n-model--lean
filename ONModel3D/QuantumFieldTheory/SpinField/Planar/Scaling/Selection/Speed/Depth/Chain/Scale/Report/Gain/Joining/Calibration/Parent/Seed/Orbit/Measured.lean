module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Balance

/-! After reflection positivity, retain the original token, physical data and the renewal on exactly that token. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit

open Filter Network Network.Flow Acceleration
open Network.Eliminate (low Label)
open High (Supply)
open High.Reprice (Transport)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Critical
open scoped Classical Topology

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {Q : FieldLaw 2} {Δ p P d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    [FiniteDimensional ℝ (low Q Δ P)] {sp : Flow.Spectrum Q Δ} {r : ℕ}
    {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {q : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {r₀ r₁ L price : ℝ} {β l : ℕ} {c₀ : κ → Label r₀ r₁ →₀ ℝ}
    {d₀ : κ → Mobius.Table.Outside →₀ ℝ}
    (t : Grade.Template sp e q y r₀ r₁ L β l c₀ d₀ price)
    {η μ θ : Wide} {X : Supply κ Q Δ p d u η}
    (J : Transport t.result.valid t.result.bound t.gain X)

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open Critical.Interaction (OrthogonalLaw Kernel)
open High.Interpret (Stamp)
open Spherical.Moment (Exchangeable)

variable {b : Table.Map X.F.Tone} {x : Table.Map t.frame.Tone}
    {K : Kernel 2} {δ : ℝ}

variable {σ : ℝ} {k : ℕ} {h : Supply.Gap σ Q Δ d} {ν : FieldLaw 2}

structure Measured (X : Supply κ Q Δ p d u η) (h : Supply.Gap σ Q Δ d) (k : ℕ)
    (b : Table.Map X.F.Tone) (x : Table.Map t.frame.Tone)
    (ν : FieldLaw 2) (K : Kernel 2) (δ : ℝ) where
  token : Token t X b x K δ
  data : Spherical.Data ν K δ
  signed : Spherical.Moment.Signed K
  observed : X.Observed h k b token.stamp

variable {t}

theorem Measured.preserved (v : Measured t X h k b x ν K δ) : Width.Preserved X b :=
  v.token.preserved v.signed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
