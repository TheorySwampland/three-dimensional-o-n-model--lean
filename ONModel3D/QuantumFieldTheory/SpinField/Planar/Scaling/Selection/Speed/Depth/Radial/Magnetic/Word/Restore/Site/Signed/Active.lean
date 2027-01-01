module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Signed.Recovery
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Height.Definition

/-! One entry radius for recovery and the reflected estimate under signed symmetry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData

open Critical Filter Reference MeasureTheory
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Chain.Scale.Report.Gain.Joining
open Selection.Letter.Packet.Field (FiniteReadout Near)
open Spherical.Cell (Marker SignedArc)

def SignedSpread (Q : FieldLaw 2) (Δ : ℝ) (ψ : RealTest) (e : Tag.Gain) (ξ ζ a : ℝ) : Prop :=
  ∃ lo > (0:ℝ), ∃ hi > (0:ℝ),
    ∀ {A : Type} [Fintype A] (ρ : Group3 →* Equiv.Perm A)
      (U : Reader (A × Tag.Bits)), Marker e ψ ξ U →
      ∀ {I : Type} (l : Filter I) [l.NeBot] [l.IsCountablyGenerated]
        (P : I → FieldLaw 2) (δ : I → ℝ), SignedArc l Q Δ ψ P δ →
        ∀ᶠ i in l, ∀ W, FiniteReadout (bits ρ) W → Near (P i) U a W →
          Height (P i) (δ i) ψ W (Δ+ζ) lo hi

def SignedActive (Q : FieldLaw 2) (Δ : ℝ) (ψ : RealTest) (e : Tag.Gain) (ξ τ : ℝ) : Prop :=
  ∃ ζ > (0:ℝ), Δ+ζ ≤ 1 ∧ ∃ a > τ,
    Spherical.Cell.SignedRecovery Q Δ ψ e ξ ζ a ∧ SignedSpread Q Δ ψ e ξ ζ a

def SignedSynchronized (Q : FieldLaw 2) (Δ : ℝ) (ψ : RealTest) (e : Tag.Gain) : Prop :=
  ∃ ξ₀ > (0:ℝ), ∀ ξ ∈ Set.Ioc (0:ℝ) ξ₀, ∃ ζ > (0:ℝ), Δ+ζ ≤ 1 ∧
    ∃ a > (0:ℝ), ∃ M ≥ (0:ℝ), Spherical.Cell.SignedCalibrated Q Δ ψ e ξ ζ a M ∧
      Spherical.Cell.SignedRecovery Q Δ ψ e ξ ζ a ∧ SignedSpread Q Δ ψ e ξ ζ a

variable {Q : FieldLaw 2} {Δ : ℝ} {ψ : RealTest} {e : Tag.Gain} {ξ τ τ₀ : ℝ}

theorem SignedActive.mono (h : SignedActive Q Δ ψ e ξ τ₀) (ht : τ ≤ τ₀) : SignedActive Q Δ ψ e ξ τ := by
  obtain ⟨ζ,hζ,hζ₁,a,ha,h⟩ := h
  exact ⟨ζ,hζ,hζ₁,a,ht.trans_lt ha,h⟩

theorem SignedActive.toActive (h : SignedActive Q Δ ψ e ξ τ) : Active Q Δ ψ e ξ τ := by
  obtain ⟨ζ,hζ,hζ₁,a,ha,hr,lo,hlo,hi,hhi,h⟩ := h
  refine ⟨ζ,hζ,hζ₁,a,ha,hr.toRecovery,lo,hlo,hi,hhi,?_⟩
  intro A _ ρ U hU I l _ _ P δ hA
  exact h ρ U hU l P δ hA.signed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
