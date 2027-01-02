module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Scheduled
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Certified.Flexible

/-! The certified moving reader survives projection onto the exact same equivariant columns and the same widths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Filter Network Network.Flow Acceleration
open Network.Eliminate (low Label)
open Calibration.High (Supply)
open Calibration.High.Reprice (Transport)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Acceleration.Start.Local (Coefficients PeriodReadout)
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Critical
open scoped Classical Topology

namespace Bare.Rooted.Stable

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
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

open Network.Flow.Slot (Mass scale)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Letter.Period.Magnetic.Report (Replacement)
open Letter.Period.Magnetic.Initial
open Speed.Depth.Chain.Lookup.Symmetry
open Gain.Ladder (tri)

variable {A : Type} [Fintype A] {σ ε : ℝ} {w M k ℓ : ℕ}

open Letter.Period.Magnetic
open Reference (Reader)

variable {ψ : RealTest} {i j n : ℕ} {f : Piece.Row i j → RealTest}
    {g : ↥(box n) → RealTest}
    {D : (Tag.Slot (Piece.Row i j) ↥(box n) → ℝ) → Law (A × Tag.Bits)}

def CertifiedScheduled (w : ℕ) (σ : ℝ) (P₀ : Calibration.Stationary.Support ψ f g D)
    (ρ : Group3 →* Equiv.Perm A) (T₁ : Reader (A × Tag.Bits)) {ε₁ : ℝ}
    (hε : 0 < ε₁) (aux : ℕ → Prop) : Prop :=
  ∀ᶠ v in 𝓝[>] (0:ℝ), ∃ μ θ : Wide, 0 < μ.val ∧ μ.val = v/2 ∧ θ.val = v ∧
    ∃ (hw : μ.val < θ.val) (hθ : θ.val ≤ 1/10), Placement.loss X.F θ.val ≤ σ ∧
    let X₀ := X.atWidth μ (hw.le.trans hθ)
    ∀ M k : ℕ, (M:ℝ)+4 < d → 0 < k →
    ∃ (G : Initial.Layout X.F u P₀.inner) (hg : Supply.Gap σ Q Δ d)
      (Y : ℝ → A × Tag.Bits → Mass X.F u),
      AnalyticAt ℝ Y Δ ∧ (∀ z, ∑ a, Y z a = Report.vacuum X.F u θ) ∧
      (∀ z, |z-Δ| ≤ σ → Represents G θ z (Y z) T₁) ∧
      (∀ z, |z-Δ| ≤ σ → Initial.Moving.Certified G θ z (Y z) T₁) ∧
      ∃ z : ℝ, ∃ δ > (0:ℝ), δ ≤ 1/10 ∧ u + (1/2+δ) < 1 ∧
      ∀ᶠ ℓ in atTop, ∀ᶠ H in atTop, ∀ b₀ > (1:ℝ),
        OrbitSchedule t J (Letter.Period.Magnetic.Recovery.Local.Start.initial (X₀.atWidth θ hθ).h X₀.c z Δ)
          hw hθ M w ℓ H δ ((X₀.atWidth θ hθ).replacement hg sp k)
          ρ (Orbit.project (bits ρ) (Y Δ)) hg.positive hε P₀.outer b₀
          (fun m => Chain.Lookup.channel ψ f g m ((width m:ℝ)^Δ) D)
          (fun m => Chain.Lookup.interior ψ f g m ((width m:ℝ)^Δ) D) aux

open Letter.Packet.Field.Symmetry (Compatible)
open Experiment

theorem certified_scheduled (hint : Price.Intertwined sp e X) {P₀ : Calibration.Stationary.Support ψ f g D}
    {ρ : Group3 →* Equiv.Perm A} {T₁ : Reader (A × Tag.Bits)} {hε : 0 < ε}
    {aux : ℕ → Prop} (he : η.val = 0) (hf : Spatial.CertifiedFlexible X w σ sp P₀ ρ T₁ hε aux)
    (hfree : Price.freeBook sp e c₀) (hp : X.F.period = (3:ℝ)^w)
    : ∀ extra : ℕ → Prop, (∀ m, aux m → extra m) →
    CertifiedScheduled t J w σ P₀ ρ T₁ hε (fun m => aux m ∧ extra m) := by
  intro extra hmore
  filter_upwards [hf] with v hv
  obtain ⟨μ,θ,hm,hm',ht,hw,hθ,hl,hv'⟩ := hv
  refine ⟨μ,θ,hm,hm',ht,hw,hθ,hl,?_⟩
  intro X₀ M k hd hk
  obtain ⟨G,hg,Y,hY,hv,hr,hr',z,δ,hδ,hδ',hu,hp'⟩ := hv' M k hd hk
  refine ⟨G,hg,Y,hY,hv,hr,hr',z,δ,hδ,hδ',hu,?_⟩
  filter_upwards [hp',Euclidean.scales X.F] with ℓ hℓ hsmall
  filter_upwards [hℓ] with H hH b₀ hb
  have hh := orbit_schedule t J hint (he.le.trans hm.le) hw hθ hfree hp hsmall hd hg z (hH b₀ hb.le)
  obtain ⟨T,hT,j₀,i₀,C,hC,f₀,hf₀⟩ := hh
  refine ⟨T,hT,j₀,i₀,C,hC,f₀,?_⟩
  filter_upwards [hf₀] with a ha
  obtain ⟨z₀,P₁,D₁,hn⟩ := ha
  refine ⟨z₀,P₁,D₁,?_⟩
  filter_upwards [hn] with n hn'
  obtain ⟨g₀,hd',hR,hr',hi',ht',h₀,h₁⟩ := hn'
  exact ⟨g₀,hd',hR,hr',hi',ht',⟨h₀,hmore _ h₀⟩,h₁⟩

variable {t J} {P₀ : Calibration.Stationary.Support ψ f g D}
    {ρ : Group3 →* Equiv.Perm A} {T₁ : Reader (A × Tag.Bits)} {hε : 0 < ε}
    {aux : ℕ → Prop}

theorem CertifiedScheduled.original (h : CertifiedScheduled t J w σ P₀ ρ T₁ hε aux) :
    OrbitScheduled t J w σ P₀ ρ T₁ hε aux := by
  filter_upwards [h] with v hv
  obtain ⟨μ,θ,hm,hm',ht,hw,hθ,hl,hn⟩ := hv
  refine ⟨μ,θ,hm,hm',ht,hw,hθ,hl,?_⟩
  intro X₀ M k hd hk
  obtain ⟨G,hg,Y,ha,hv,hr,_,H⟩ := hn M k hd hk
  exact ⟨G,hg,Y,ha,hv,hr,H⟩

end Bare.Rooted.Stable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
