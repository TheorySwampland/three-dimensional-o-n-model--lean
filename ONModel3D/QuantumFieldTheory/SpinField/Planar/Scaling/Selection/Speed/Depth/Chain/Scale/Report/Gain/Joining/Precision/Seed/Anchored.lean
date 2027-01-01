module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.FieldAccess
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Schedule

/-! The measured model uses exactly the channel of the block at
depth m. The field and its finite charts use the template frame. -/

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

namespace Bare.Rooted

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

open NonGaussian MeasureTheory Stress Reference
open Letter.Packet.Field (Model)
open Letter.Period.Magnetic.Short.Free (Fields)
open Chain.Scale.Cap.Physical (CanChoose Design Stationary)
open Chain.Lookup (Witness)
open Chain.Lookup.Symmetry.Interval.Leg (Evidence entry)
open Equator.Law (dimension)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {p₀ : RealTest}
    {e₀ : Tag.Gain} {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {i j n : ℕ} {f : Piece.Row i j → RealTest} {ψ : RealTest}
    {R₀ : Tag.Vector (Piece.Row i j) → Law A} {ε₀ d₂ : ℝ} {c : Spacing}
    {h : Tag.Fits ν ε₀ f R₀ e₀ d₂} {hψ : Stair.Interior ψ} {ρ : Group3 →* Equiv.Perm A}
    {ξ θ₀ δ₀ τ α γ t₀ : ℝ} {g : ↥(box n) → RealTest}
    {D : (Tag.Slot (Piece.Row i j) ↥(box n) → ℝ) → Law (A × Tag.Bits)}
    {η₁ σ ε₁ : ℝ} {m : ℕ}

def Anchored (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily) (p₀ : RealTest)
    (c : Spacing) (h : Tag.Fits ν ε₀ f R₀ e₀ d₂) (ψ : RealTest) (ξ τ : ℝ)
    (g : ↥(box n) → RealTest) (t₀ : ℝ)
    (D : (Tag.Slot (Piece.Row i j) ↥(box n) → ℝ) → Law (A × Tag.Bits))
    (ρ : Group3 →* Equiv.Perm A) (σ : ℝ) (m : ℕ) : Prop :=
  ∃ (v : Model Q Δ m (A × Tag.Bits)) (s : Stationary v)
    (hv : Witness hν S p₀ c h ψ ξ τ g t₀ D ρ v)
    (hp₀ : 0 < entry v.system v.W 0 0) (z : Design v y) (W : Fields z.coordinates (Δ+2*σ)),
    s.rank = r ∧ v.K = Lookup.channel ψ f g m ((width m:ℝ)^Δ) D ∧
    Radial.Magnetic.Word.Survey.Verified v ∧ W.seed.Cubic ∧
    W.seed = Radial.Magnetic.Word.Seed.physical v hv.action hp₀ ∧
    z.setup.orthonormalBasis = y ∧ BaseTest X ∧ FieldFamily t J W

theorem anchored_of_evidence
    (ha : Evidence hν hS p₀ Q Δ c h hψ ρ ξ θ₀ δ₀ τ α γ t₀ g D η₁ σ m)
    (hc : CanChoose ν S p₀ ε₁) (he : ε₀ ≤ ε₁) (hp : p₀ ≠ 0)
    (hw : Equator.Rigid.Measured ν S p₀) (hQ : Q ∈ clusterLaws ν S p₀)
    (hΔ : Δ = dimension p₀ Q) (hσ : 0 < σ) (hgap : Δ + 4*σ < 3/2)
    (hl : low Q Δ (Δ+4*σ) = low Q Δ Δ) (hb : X.F.ends = t.book.ends) :
    Anchored t J hν S p₀ c h ψ ξ τ g t₀ D ρ σ m := by
  obtain ⟨v,s,hv,hp₀,z,W,hr,hk,hv',hs,hw'⟩ :=
    ha.aligned_fields (sp := sp) hc he hp hw hQ hΔ hσ hgap hl y
  exact ⟨v,s,hv,hp₀,z,W,hr,hk,hv',hs,hw',field_access t J hb z W⟩

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
