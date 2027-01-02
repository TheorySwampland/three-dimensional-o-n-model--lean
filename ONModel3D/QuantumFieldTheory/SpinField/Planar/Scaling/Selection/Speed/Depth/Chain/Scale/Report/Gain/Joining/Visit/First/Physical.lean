module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.First.Calibrated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Bound.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Continuous.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Symmetry.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth.Result

/-! The calibrated survey has compact moments, real covariance and smooth kernels, with the signed symmetry on the original field law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Short (units locations)
open Letter.Stationary (Generates)
open UniqueCFT.Rigidity.Arc (complexSeries)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical (Data Heights KernelBound)
open MvPowerSeries Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Letter.Packet.Field.Model Q Δ m A}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {α : ℝ} {u : Short.Free.Fields a α}
    {κ : Type} [Fintype κ] {F : Frame κ} {o : F.Tables} {η : Wide}
    (y : Survey u o η)
    {σ : Type} [Fintype σ] {g : σ → (Fin r → ℝ) → ℝ}
    {I : Type*} {l : Filter I} {z : I → (Fin r → ℝ)} {P : I → FieldLaw 2}

open Equator.Rigid (normalizedLaw)
open Speed.Depth.Chain.Scale.Report.Gain.Joining
open Spherical.Moment (generate)
open Spherical.Pressure (Calibrated)

variable {d : ℝ} {p : Seminorm ℝ (SpinTest 2)} {C : ℝ}

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

theorem qualified (hi : Letter.Stationary.Generates (fun i => complexSeries (Fin r) (a.drift i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0) (hz : Tendsto z l (𝓝 0))
    (hs : ∀ᶠ i in l, (fun j => g j (z i)) = 0)
    (hΔ : 0 < Δ) (hd : Δ < d) (hw : Initial.Admissible F η d)
    (hQ : Spherical.Base (normalizedLaw Q))
    (hc : ∀ᶠ i in l, Critical.Interaction.Conformal (y.kernel (z i)) (y.exponent (z i)))
    (ha : ∀ᶠ i in l, Calibrated (normalizedLaw Q) p C (generate (y.kernel (z i)))) :
    ∀ᶠ i in l, ∀ μ, Reference.Generates (Reference.line (generate (y.kernel (z i)))) μ →
      Spherical.Physical Q p C (Reference.line (generate (y.kernel (z i)))) μ
        (y.kernel (z i)) (y.exponent (z i)) ∧ Spherical.SignedLaw μ := by
  filter_upwards [hc,ha,hs,hz.eventually (y.priced_at hi hg hΔ hd),
    hz.eventually (y.kernel_continuous hi hg),hz.eventually (y.signed_law hi hg)]
    with i h₁ h₂ h₃ h₄ h₅ h₆ μ hμ
  have hm := y.compact_moments hw (h₄ h₃) hμ
  have ho := Spherical.covariance hμ hm h₁
  have hp := Spherical.half_plane ho (h₂.experiment.half hQ hμ)
  exact ⟨⟨h₂.experiment,hm,Spherical.smooth_of_positive (Spherical.products hμ)
    hm (h₅ h₃) hp h₁,h₁⟩,h₆ h₃ μ hμ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey
end
