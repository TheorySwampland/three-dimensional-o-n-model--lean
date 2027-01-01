module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Symmetry.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Symmetry.Source

/-! The signed jet equations give exact symmetries of the moving probability law on the common real zero set. -/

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
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical (SignedLaw)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Moment (Signed generate)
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

open Recovery.Letter.Restart.Symmetry (Spin)
open Mark (moment word)
open QFTInfra.Foundation (Config)
open Short.Free (permute factor sign_word)

theorem signed_kernel (hi : Generates (fun i => complexSeries (Fin r) (a.drift i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0) :
    ∀ᶠ z in 𝓝 0, (fun i => g i z) = 0 → Signed (y.kernel z) := by
  filter_upwards [y.signed_words hi hg] with z hz hv n ρ c x
  by_cases hx : Function.Injective x
  · simp only [kernel,ite_eq_left hx]
    exact hz hv ρ (raw c x)
  simp only [kernel,ite_eq_right hx,Equator.Rigid.normalizedKernel,Equator.Magnetic.kernel,mul_zero]

theorem signed_law (hi : Generates (fun i => complexSeries (Fin r) (a.drift i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0) :
    ∀ᶠ z in 𝓝 0, (fun i => g i z) = 0 → ∀ μ,
      Reference.Generates (Reference.line (generate (y.kernel z))) μ → SignedLaw μ :=
  (y.signed_kernel hi hg).mono fun _ hz hv _ hμ => (hz hv).law hμ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey
end
