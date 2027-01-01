module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell.Finite

/-! Keep an interval of positive magnetic amplitudes and the reflected
power estimate at the same spectral height as the stationary construction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData

open Critical Filter Reference MeasureTheory
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Chain.Scale.Report.Gain.Joining
open Selection.Letter.Packet.Field (FiniteReadout Near)
open Spherical.Cell (Marker Arc spinRow)
open Response.Block (Marks High)

def Height {A : Type} [Fintype A] (μ : FieldLaw 2) (δ : ℝ) (ψ : RealTest)
    (W : Reader (A × Tag.Bits)) (p lo hi : ℝ) : Prop :=
  ∃ c ∈ Set.Icc lo hi, ∀ j : Fin 2, ∃ X : Sphere.Row, Marks W j X ∧
    High μ δ p (Sphere.remainder X (spinRow ψ j) c)

def Spread (Q : FieldLaw 2) (Δ : ℝ) (ψ : RealTest) (e : Tag.Gain) (ξ ζ a : ℝ) : Prop :=
  ∃ lo > (0:ℝ), ∃ hi > (0:ℝ),
    ∀ {A : Type} [Fintype A] (ρ : Group3 →* Equiv.Perm A)
      (U : Reader (A × Tag.Bits)), Marker e ψ ξ U →
      ∀ {I : Type} (l : Filter I) [l.NeBot] [l.IsCountablyGenerated]
        (P : I → FieldLaw 2) (δ : I → ℝ), Arc l Q Δ ψ P δ →
        ∀ᶠ i in l, ∀ W, FiniteReadout (bits ρ) W → Near (P i) U a W →
          Height (P i) (δ i) ψ W (Δ+ζ) lo hi

def Active (Q : FieldLaw 2) (Δ : ℝ) (ψ : RealTest) (e : Tag.Gain) (ξ τ : ℝ) : Prop :=
  ∃ ζ > (0:ℝ), Δ+ζ ≤ 1 ∧ ∃ a > τ,
    Spherical.Cell.Recovery.{0} Q Δ ψ e ξ ζ a ∧ Spread Q Δ ψ e ξ ζ a

def Synchronized (Q : FieldLaw 2) (Δ : ℝ) (ψ : RealTest) (e : Tag.Gain) : Prop :=
  ∃ ξ₀ > (0:ℝ), ∀ ξ ∈ Set.Ioc (0:ℝ) ξ₀, ∃ ζ > (0:ℝ), Δ+ζ ≤ 1 ∧
    ∃ a > (0:ℝ), ∃ M ≥ (0:ℝ), Spherical.Cell.Calibrated.{0} Q Δ ψ e ξ ζ a M ∧
      Spherical.Cell.Recovery.{0} Q Δ ψ e ξ ζ a ∧ Spread Q Δ ψ e ξ ζ a

variable {Q : FieldLaw 2} {Δ : ℝ} {ψ : RealTest} {e : Tag.Gain} {ξ τ τ₀ : ℝ}

theorem Active.mono (h : Active Q Δ ψ e ξ τ₀) (ht : τ ≤ τ₀) : Active Q Δ ψ e ξ τ := by
  obtain ⟨ζ,hζ,hζ₁,a,ha,h⟩ := h
  exact ⟨ζ,hζ,hζ₁,a,ht.trans_lt ha,h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
