module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Amplitude

/-! Along a stationary zero sequence, the ordinary survey determines
both the physical normalization and the radial spectrum used for the
leading colour. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading

open Network Network.Flow Filter Critical QFTInfra.Foundation Stress
open Critical.Interaction (Kernel OrthogonalLaw UnitTwoPoint)
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic
open Equator.Rigid (normalizedLaw)
open UniqueCFT.Rigidity.Arc (complexSeries)
open scoped Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Letter.Packet.Field.Model Q Δ m A}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {α : ℝ} {u : Short.Free.Fields a α}
    {κ : Type} [Fintype κ] {F : Frame κ} {o : F.Tables} {η : Wide}
    (y : Network.Flow.Grade.Survey u o η)
    {τ : Type} [Fintype τ] {g : τ → (Fin r → ℝ) → ℝ}
    {I : Type*} {l : Filter I} {z : I → Fin r → ℝ}
    {P : I → FieldLaw 2} {G : I → Reference.Source} {p : Seminorm ℝ (SpinTest 2)} {C : ℝ}

theorem physical (sp : Spectrum Q Δ) (hQ : Spherical.Base (normalizedLaw Q))
    (hi : Letter.Stationary.Generates (fun i => complexSeries (Fin r) (a.drift i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0) (hz : Tendsto z l (𝓝 0))
    (he : ∀ᶠ i in l, (fun j => g j (z i)) = 0)
    (hp : ∀ᶠ i in l, Reference.Generates (G i) (P i))
    (hw : ∀ᶠ i in l, Spherical.Physical Q p C (G i) (P i) (y.kernel (z i)) (y.exponent (z i)))
    (ho : ∀ᶠ i in l, OrthogonalLaw (P i))
    (hh : Spherical.Heights l (y.kernel ∘ z) (y.exponent ∘ z) Q Δ) :
    Spherical.Arbitrary l (y.kernel ∘ z) (y.exponent ∘ z) Q Δ ∧
    (∀ᶠ i in l, Spherical.Data (P i) (y.kernel (z i)) (y.exponent (z i))) ∧
    (∀ᶠ i in l, UnitTwoPoint (y.kernel (z i)) (y.exponent (z i))) := by
  have hd := (hw.and hp).mono fun _ h => (Spherical.realized h.1 hQ h.2).2
  refine ⟨Spherical.arbitrary sp (P := P) hd (y.exponent_limit hz) (y.kernel_limit hz) hh,hd,?_⟩
  filter_upwards [hw,ho,hz.eventually (y.amplitude hi hg),he] with i h₁ h₂ h₃ h₄
  exact h₁.twoPoint h₂ (h₃ h₄)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading
end
