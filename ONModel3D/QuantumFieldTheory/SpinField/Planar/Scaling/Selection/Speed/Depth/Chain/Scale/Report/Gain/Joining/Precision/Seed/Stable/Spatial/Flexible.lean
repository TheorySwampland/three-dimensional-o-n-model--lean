module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Flexible
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Stable.Spatial.Mesh

/-! Keep the same physical spatial action when the two widths are
chosen inside any prescribed neighborhood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Filter Network Network.Flow Acceleration
open Network.Eliminate (low)
open Calibration.High (Supply)
open Network.Flow.Slot (Mass scale)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open UniqueCFT.Report (Law)
open Letter.Period.Magnetic Letter.Period.Magnetic.Initial
open Critical MeasureTheory NonGaussian Stress Reference
open scoped Classical Topology

namespace Bare.Rooted.Stable.Spatial

variable {κ A : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype A]
    {Q : FieldLaw 2} {Δ p d u σ ε : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {η : Wide} {w : ℕ} {book : Flow.Mark.Book κ}
    {ψ : RealTest} {i j n : ℕ} {f : Piece.Row i j → RealTest}
    {g : ↥(box n) → RealTest}
    {D : (Tag.Slot (Piece.Row i j) ↥(box n) → ℝ) → Law (A × Tag.Bits)}

set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

def Flexible (X₀ : Supply κ Q Δ p d u η) (w : ℕ) (σ : ℝ) (sp : Flow.Spectrum Q Δ)
    (P₀ : Calibration.Stationary.Support ψ f g D) (ρ : Group3 →* Equiv.Perm A)
    (T₁ : Reader (A × Tag.Bits)) {ε₁ : ℝ} (hε : 0 < ε₁) (aux : ℕ → Prop) : Prop :=
  ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ μ θ : Wide, 0 < μ.val ∧ μ.val = t/2 ∧ θ.val = t ∧
    ∃ (hw : μ.val < θ.val) (hθ : θ.val ≤ 1/10), Placement.loss X₀.F θ.val ≤ σ ∧
    let X := X₀.atWidth μ (hw.le.trans hθ)
    ∀ M k : ℕ, (M:ℝ)+4 < d → 0 < k →
    ∃ (G : Initial.Layout X.F u P₀.inner) (hg : Supply.Gap σ Q Δ d)
      (Y : ℝ → A × Tag.Bits → Mass X.F u),
      AnalyticAt ℝ Y Δ ∧ (∀ z, ∑ a, Y z a = Report.vacuum X.F u θ) ∧
      (∀ z, |z-Δ| ≤ σ → Represents G θ z (Y z) T₁) ∧
      ∃ z : ℝ, ∃ δ > (0:ℝ), δ ≤ 1/10 ∧ u + (1/2+δ) < 1 ∧
      ∀ᶠ l in atTop, ∀ᶠ H in atTop, ∀ b₀ ≥ (1:ℝ),
        Sensed X (Letter.Period.Magnetic.Recovery.Local.Start.initial (X.atWidth θ hθ).h X.c z Δ) M w l H δ ((X.atWidth θ hθ).replacement hg sp k)
          ρ (Orbit.project (bits ρ) (Y Δ)) hw hθ hg.positive hε P₀.outer b₀
          (fun m => Chain.Lookup.channel ψ f g m ((width m:ℝ)^Δ) D)
          (fun m => Chain.Lookup.interior ψ f g m ((width m:ℝ)^Δ) D) aux

variable {sp : Flow.Spectrum Q Δ} {P₀ : Calibration.Stationary.Support ψ f g D}
    {ρ : Group3 →* Equiv.Perm A} {T₁ : Reader (A × Tag.Bits)} {hε : 0 < ε}
    {aux : ℕ → Prop}

theorem Generates.flexible (h : Generates Q Δ σ sp P₀ ρ T₁ hε aux)
    (X : Supply κ Q Δ p d u η) (hσ : 0 < σ) (hp : X.F.period = (3:ℝ)^w)
    (hu : P₀.inner < u) (htu : P₀.outer < u)
    (he : X.F.ends = book.ends) (hi : Flow.Mark.Orbit.Invariant book ℝ) :
    Flexible X w σ sp P₀ ρ T₁ hε aux := by
  filter_upwards [Chain.Scale.Cap.Physical.widths X.F hσ] with t ht
  obtain ⟨ht,hθ,hl,hw,_,_⟩ := ht
  have ht' : t ≤ 1 := hθ.trans (by norm_num)
  let μ : Wide := ⟨t/2,(half_pos ht).le,hw.le.trans ht'⟩
  let θ : Wide := ⟨t,ht.le,ht'⟩
  refine ⟨μ,θ,half_pos ht,rfl,rfl,hw,hθ,hl,?_⟩
  intro X₁ M k hd hk
  exact h (θ := θ) X₁ hp hd hk hu htu he hi hw hθ hl

end Bare.Rooted.Stable.Spatial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
