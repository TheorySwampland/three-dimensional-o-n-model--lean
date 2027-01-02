module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Active.Secured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Active.Entire
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Certified.Generate

/-! Use the full triadic renewal tail on the original fitted tag, so that the high and low observations share the same certified input. -/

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
open Speed.Depth.Chain.Lookup.Symmetry
open Critical MeasureTheory NonGaussian Stress
open Gain.Ladder (tri width_tri)
open Equator.Rigid (normalizedKernel)
open Stress.Fusion.Odd (Full)
open scoped Classical Topology

namespace Bare.Rooted.Stable.Spatial

variable {κ A : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {η θ : Wide} (X₀ : Supply κ Q Δ p d u η) {w l k M : ℕ}
    {H σ ε T : ℝ} {book : Flow.Mark.Book κ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {p₀ ψ : RealTest} {c : Spacing} {e : Tag.Gain} {i j n : ℕ}
    {f : Piece.Row i j → RealTest} {R : Tag.Vector (Piece.Row i j) → Law A}
    {d₀ : ℝ} {h : Tag.Fits ν ε f R e d₀} {hψ : Stair.Interior ψ}
    {ρ : Group3 →* Equiv.Perm A} {ξ θ₀ δ₀ τ α γ t η₀ : ℝ}
    {g : ↥(box n) → RealTest}
    {D : (Tag.Slot (Piece.Row i j) ↥(box n) → ℝ) → Law (A × Tag.Bits)}

set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 3400000
set_option maxRecDepth 4096

open Letter.Packet.Field (rebase)
open Reference (Reader)
open Meet.Restart.Tagged (reader)
open Gain.Carrier.Common (HarmonicStart)

variable {c₁ r₁ k₁ δ₁ : ℝ} {V : ℝ → Reader (A × Tag.Bits)}

open Chain.Scale.Cap.Physical (Stationary choose_tolerance)
open Letter.Packet.Field (Model)
open Equator.Rigid (Measured)
open Equator.Law (dimension)
open Letter.Period.Magnetic.Short.Free (Fields)
variable {v₀ : Model Q Δ (tri w) (A × Tag.Bits)}

theorem secured_of_tail (sp : Flow.Spectrum Q Δ) (hσ : 0 < σ) (hs : Δ+4*σ < 3/2)
    (hgap : low Q Δ (Δ+4*σ) = low Q Δ Δ) (hfull : Full (normalizedKernel Q) Δ)
    (P₀ : Calibration.Stationary.Support ψ f g D)
    (hT : HarmonicStart R) (hc : 0 < c₁)
    (hV : Interval.Segment (bits ρ) (reader h ψ ξ) ((reader h ψ ξ).law 0) c₁ k₁ δ₁ r₁ V)
    (hv : ∀ y, |y-c₁| ≤ r₁ → Interval.Leg.Cell (bits ρ) (rebase Q c (V y)) ∧
      Interval.Leg.coefficient sp.system (rebase Q c (V y)) = y)
    (haux : ∀ᶠ j in atTop, let m := tri j
      let Γ := Letter.Packet.Sensor.step Δ (Chain.Lookup.channel ψ f g m ((width m:ℝ)^Δ) D)
      (Interval.Leg.Evidence hν hS p₀ Q Δ c h hψ ρ ξ θ₀ δ₀ τ α γ t g D η₀ σ m ∧
       Chain.Scale.Report.Gain.Joining.Packet.SignedValid Q Δ c ψ (bits ρ) (reader h ψ ξ)
         (Chain.Lookup.channel ψ f g m ((width m:ℝ)^Δ) D) τ) ∧
      Interval.Estimate c₁ r₁
        (fun y => Interval.Leg.coefficient sp.system (Γ (rebase Q c (V y)))) ∧
      ∀ y, |y-c₁| ≤ r₁ → Interval.Leg.Cell (bits ρ) (Γ (rebase Q c (V y))))
    (hp : p₀ ≠ 0) (hw : Measured ν S p₀) (hQ : Q ∈ clusterLaws ν S p₀)
    (hΔ : Δ = dimension p₀ Q) (he : ε ≤ (choose_tolerance hν hS hp hw).choose)
    (hw₀ : 0 < w) (s : Stationary v₀) (W : Fields s.coordinates (Δ+2*σ)) :
    Secured sp P₀ (rebase Q c (reader h ψ ξ)) (sub_pos.mpr (hV.small.trans_lt (half_lt_self hc)))
      hν S p₀ c h ξ τ t ρ σ s W
      (Interval.Leg.Evidence hν hS p₀ Q Δ c h hψ ρ ξ θ₀ δ₀ τ α γ t g D η₀ σ) := by
  have hg : CertifiedGenerates Q Δ σ sp P₀ ρ (rebase Q c (reader h ψ ξ))
      (sub_pos.mpr (hV.small.trans_lt (half_lt_self hc)))
      (Interval.Leg.Evidence hν hS p₀ Q Δ c h hψ ρ ξ θ₀ δ₀ τ α γ t g D η₀ σ) :=
    certified_generate sp hσ hs hgap hfull P₀ hT hc hV hv
      (haux.mono fun _ hj => ⟨hj.1.1,hj.2⟩)
  exact hg.secure (choose_tolerance hν hS hp hw).choose_spec.2 he hp hw hQ hΔ hσ hs hgap hw₀ s W

end Bare.Rooted.Stable.Spatial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
