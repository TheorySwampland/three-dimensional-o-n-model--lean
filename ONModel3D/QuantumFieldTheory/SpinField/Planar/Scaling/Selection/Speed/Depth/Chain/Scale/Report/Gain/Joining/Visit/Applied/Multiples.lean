module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Initial.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Active.Entire

/-! The complete tail of signed experiments gives one calibrated short branch on every sufficiently late multiple. -/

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

namespace Bare.Rooted.Stable

variable {κ A : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {η θ : Wide} {k : ℕ}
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
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Letter.Packet.Field (rebase)
open Reference (Reader)
open Meet.Restart.Tagged (reader)
open Gain.Carrier.Common (HarmonicStart)

variable {c₁ r₁ k₁ δ₁ : ℝ} {V : ℝ → Reader (A × Tag.Bits)}

open Chain.Scale.Cap.Physical (Coating)
open Letter.Packet.Field.Annulus.Symmetry (fixedEigen sector)
open Calibration.High.Reprice (Transport)

variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ 44)] [FiniteDimensional ℝ (low Q Δ 3)]
    {sp : Flow.Spectrum Q Δ}
    {E : OrthonormalBasis κ ℝ (low Q Δ 44)}
    {q : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal 44)}
    (L : Chain.Scale.Cap.Physical.Layout hν S p₀ sp E q)
    {μ : Wide} {r : ℕ} {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}

theorem available (hσ : 0 < σ) (hs : Δ+4*σ < 3/2)
    (hgap : low Q Δ (Δ+4*σ) = low Q Δ Δ) (hfull : Full (normalizedKernel Q) Δ)
    (P₀ : Calibration.Stationary.Support ψ f g D)
    (hT : HarmonicStart R) (hc : 0 < c₁)
    (hV : Interval.Segment (bits ρ) (reader h ψ ξ) ((reader h ψ ξ).law 0) c₁ k₁ δ₁ r₁ V)
    (hv : ∀ y, |y-c₁| ≤ r₁ → Interval.Leg.Cell (bits ρ) (rebase Q c (V y)) ∧
      Interval.Leg.coefficient sp.system (rebase Q c (V y)) = y)
    (hl : L.Projected) (hw : μ.val < θ.val)
    (hθ : θ.val ≤ 1/10) (hloss : Placement.loss L.first.frame θ.val ≤ σ) :
    ∀ᶠ k in atTop, ( ∀ᶠ j in atTop, let m := tri j
      let Γ := Letter.Packet.Sensor.step Δ (Chain.Lookup.channel ψ f g m ((width m:ℝ)^Δ) D)
      (Interval.Leg.Evidence hν hS p₀ Q Δ c h hψ ρ ξ θ₀ δ₀ τ α γ t g D η₀ σ m ∧
       Chain.Scale.Report.Gain.Joining.Packet.SignedValid Q Δ c ψ (bits ρ) (reader h ψ ξ)
         (Chain.Lookup.channel ψ f g m ((width m:ℝ)^Δ) D) τ) ∧
      Interval.Estimate c₁ r₁
        (fun y => Interval.Leg.coefficient sp.system (Γ (rebase Q c (V y)))) ∧
      ∀ y, |y-c₁| ≤ r₁ → Interval.Leg.Cell (bits ρ) (Γ (rebase Q c (V y)))) →
      CertifiedChoice L ρ hθ μ (rebase Q c (reader h ψ ξ)) c₁ σ P₀ (tri (L.a*k)) := by
  refine eventually_all.mpr fun haux => ?_
  have ht : Tendsto (fun k : ℕ => L.a*k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k L.depth) tendsto_id
  exact certified_choice L hσ hs hgap hfull P₀ hT hc hV hv
    (ht.eventually (haux.mono fun _ h => And.intro h.1.1 h.2)) hl hw hθ hloss

end Bare.Rooted.Stable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
