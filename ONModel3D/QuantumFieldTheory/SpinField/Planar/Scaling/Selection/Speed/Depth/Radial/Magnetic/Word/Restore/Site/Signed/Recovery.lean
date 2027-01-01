module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Signed.Arc
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell.Recovery

/-! Uniform calibration and recovery on moving laws with signed internal
symmetry. Restriction recovers the statements for orthogonal laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell

open Critical Reference Filter
open Recovery.Layer.Match Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Letter.Packet.Field (Inside Near)
open Response.Block (Profile)

def SignedCalibrated (Q : FieldLaw 2) (Δ : ℝ) (ψ : RealTest) (e : Tag.Gain)
    (ξ ζ a M : ℝ) : Prop :=
  ∀ {A : Type} [Fintype A] (ρ : Group3 →* Equiv.Perm A)
    (U : Reader (A × Tag.Bits)), Marker e ψ ξ U →
    ∀ {I : Type} (l : Filter I) [l.NeBot] [l.IsCountablyGenerated]
      (P : I → FieldLaw 2) (δ : I → ℝ), SignedArc l Q Δ ψ P δ →
      ∀ᶠ i in l, Sphere.Positive (P i) (δ i) ∧
        Profile (P i) (δ i) (Δ+ζ) (bits ρ) U a (1/2) 2 M

def SignedChoice (Q : FieldLaw 2) (Δ : ℝ) (ψ : RealTest) (e : Tag.Gain) : Prop :=
  ∃ ξ₀ > (0:ℝ), ∀ ξ ∈ Set.Ioc (0:ℝ) ξ₀, ∃ ζ > (0:ℝ), Δ+ζ ≤ 1 ∧
    ∃ a > (0:ℝ), ∃ M ≥ (0:ℝ), SignedCalibrated Q Δ ψ e ξ ζ a M

def SignedRecovery (Q : FieldLaw 2) (Δ : ℝ) (ψ : RealTest) (e : Tag.Gain) (ξ ζ a : ℝ) : Prop :=
  ∀ {A : Type} [Fintype A] (ρ : Group3 →* Equiv.Perm A)
    (U : Reader (A × Tag.Bits)), Marker e ψ ξ U →
    ∀ {I : Type} (l : Filter I) [l.NeBot] [l.IsCountablyGenerated]
      (P : I → FieldLaw 2) (δ : I → ℝ), SignedArc l Q Δ ψ P δ →
      ∀ᶠ i in l, δ i < Δ+ζ ∧ ∀ (W : Reader (A × Tag.Bits)) (r : ℝ),
        Inside W r → r < 1/2 → Letter.Packet.Field.Symmetry.Almost (bits ρ) (P i) W →
        Near (P i) U a W → Residue (P i) ψ W (Δ+ζ)

variable {Q : FieldLaw 2} {Δ : ℝ} {ψ : RealTest} {e : Tag.Gain} {ξ ζ a M : ℝ}

theorem SignedRecovery.toRecovery (h : SignedRecovery Q Δ ψ e ξ ζ a) :
    Recovery.{0} Q Δ ψ e ξ ζ a := by
  intro A _ ρ U hU I l _ _ P δ hA
  exact h ρ U hU l P δ hA.signed

theorem SignedCalibrated.toCalibrated (h : SignedCalibrated Q Δ ψ e ξ ζ a M) :
    Calibrated.{0} Q Δ ψ e ξ ζ a M := by
  intro A _ ρ U hU I l _ _ P δ hA
  exact h ρ U hU l P δ hA.signed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell
end
