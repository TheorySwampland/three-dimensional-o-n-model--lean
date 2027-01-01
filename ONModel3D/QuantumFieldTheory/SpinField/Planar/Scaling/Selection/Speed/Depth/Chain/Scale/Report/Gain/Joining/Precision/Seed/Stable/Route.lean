module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Assemble
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Stable.Threshold
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Evidence

/-! Fix one route for the actual reference channel, independent
of the offset used on the visiting sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Filter Network Network.Flow Acceleration
open Network.Eliminate (low Label)
open Calibration.High (Supply)
open Network.Flow.Slot (Mass scale)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open UniqueCFT.Report (Law)
open Letter.Period.Magnetic Letter.Period.Magnetic.Initial
open Critical MeasureTheory NonGaussian Stress Reference
open scoped Classical Topology

namespace Bare.Rooted.Stable

variable {κ A : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ p d u σ ε : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {η : Wide} {w : ℕ} {book : Flow.Mark.Book κ}
    {ψ : RealTest} {i j n : ℕ} {f : Piece.Row i j → RealTest}
    {g : ↥(box n) → RealTest}
    {D : (Tag.Slot (Piece.Row i j) ↥(box n) → ℝ) → Law (A × Tag.Bits)}

set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

open Letter.Packet.Field.Annulus.Symmetry (fixedEigen sector fixedEigen_finite)

open Chain.Scale.Cap.Physical (Stationary CanChoose)
open Chain.Lookup.Symmetry.Interval.Leg (Evidence)
open Gain.Ladder (tri width_tri)
open Letter.Packet.Field (Model)
open Letter.Period.Magnetic.Short.Free (Fields)
open Equator.Law (dimension)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {p₀ : RealTest}
    {e₀ : Tag.Gain} {R₀ : Tag.Vector (Piece.Row i j) → Law A}
    {ε₀ ε₁ d₂ : ℝ} {c₀ : Spacing} {h : Tag.Fits ν ε₀ f R₀ e₀ d₂}
    {hψ : Stair.Interior ψ} {ρ : Group3 →* Equiv.Perm A}
    {ξ θ₀ δ₀ τ α γ t₀ η₁ : ℝ} {sp : Spectrum Q Δ}
    {P₀ : Calibration.Stationary.Support ψ f g D}
    {T₁ : Reader (A × Tag.Bits)} {hε : 0 < ε}
    {v₀ : Model Q Δ (tri w) (A × Tag.Bits)}


open Chain.Lookup (Witness Approximation)
open Chain.Lookup.Symmetry.Interval.Leg (entry)
open Selection.Return.Local.Smooth (Available)
open Carrier.Spin.Run (Aligned Comparisons)
open Recovery.Letter.Restart.Symmetry (Adapted Invariant Arranged)
open Meet.Restart (joint)
open Recovery.Letter.Restart

variable {a b B H χ : ℝ}

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 6144 in
theorem First.route
    (hs : First sp P₀ T₁ hε hν S p₀ c₀ h ξ τ t₀ ρ σ (Evidence hν hS p₀ Q Δ c₀ h hψ ρ ξ θ₀ δ₀ τ α γ t₀ g D η₁ σ) w)
    (ha : Evidence hν hS p₀ Q Δ c₀ h hψ ρ ξ θ₀ δ₀ τ α γ t₀ g D η₁ σ (tri w))
    (hp : p₀ ≠ 0) (hQ : Q ∈ clusterLaws ν S p₀) (hc : (joint hν S p₀ Q c₀).NeBot)
    (hcmp : Comparisons hν hS p₀ Q Δ (tri w) a b)
    (hη : 0 < η₁) (hεη : ε₀ ≤ η₁) (hδ : η₁ ≤ b) (hle : ε₀ ≤ a) (hα : α ≤ 1/2)
    (hf : Adapted f R₀ ρ) (hi : Invariant ψ) (hg : Arranged g)
    (hD : Approximation (Normalize.table ↥(box n) t₀ (Tag.channel e₀ R₀ ξ)) B H χ D) :
  ∃ (v : Model Q Δ (tri w) (A × Tag.Bits)) (s : Stationary v)
    (hv : Witness hν S p₀ c₀ h ψ ξ τ g t₀ D ρ v)
    (hp₀ : 0 < entry v.system v.W 0 0) (W : Fields s.coordinates (Δ+2*σ)),
    Available s.setup ∧ Radial.Magnetic.Word.Survey.Verified v ∧ W.seed.Cubic ∧
    W.seed = Radial.Magnetic.Word.Seed.physical v hv.action hp₀ ∧
    Provides sp P₀ T₁ hε hν S p₀ c₀ h ξ τ t₀ ρ σ s W (Evidence hν hS p₀ Q Δ c₀ h hψ ρ ξ θ₀ δ₀ τ α γ t₀ g D η₁ σ) ∧
    ∃ r : Carrier.Tier.Route (A × Tag.Bits) (Word (A × Tag.Bits) (tri w)),
      Experiment.Assembled hν S p₀ c₀ v (Meet.Restart.Tagged.reader h ψ ξ)
        (Chain.Lookup.letters hν S h ψ ξ g (tri w) ((width (tri w):ℝ)^Δ) t₀ D)
        s.coordinates.detector ε₀ η₁ r := by
  obtain ⟨v,s,hv,hp₀,W,h₁,h₂,h₃,h₄,h₅⟩ := hs
  exact ⟨v,s,hv,hp₀,W,h₁,h₂,h₃,h₄,h₅,Experiment.assembled hcmp hp hQ hη hεη hδ hle hα
    ha.1 ha.2.1 hf hi hg hD hc v hv s.outer s.setup s.coordinates⟩

end Bare.Rooted.Stable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
