module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Active.Secured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pair.Vacuum

/-! Two calibrated templates on the same measured columns. The weaker protection supplies a spherical reading and the stronger one is retained at every active site. -/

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

namespace Bare.Rooted.Stable.Spatial

variable {κ A : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ p d u σ ε : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {η : Wide} {w : ℕ} {book : Flow.Mark.Book κ}
    {ψ : RealTest} {i j n : ℕ} {f : Piece.Row i j → RealTest}
    {g : ↥(box n) → RealTest}
    {D : (Tag.Slot (Piece.Row i j) ↥(box n) → ℝ) → Law (A × Tag.Bits)}

set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 3600000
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


def Twin (sp : Spectrum Q Δ)
    (P₀ : Calibration.Stationary.Support ψ f g D) (T₁ : Reader (A × Tag.Bits)) (hε : 0 < ε)
    (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily) (p₀ : RealTest)
    (c₀ : Spacing) (h : Tag.Fits ν ε₀ f R₀ e₀ d₂) (ξ τ t₀ : ℝ)
    (ρ : Group3 →* Equiv.Perm A) (σ : ℝ)
    (s : Stationary v₀) (W : Fields s.coordinates (Δ+2*σ)) (aux : ℕ → Prop) : Prop :=
  ∃ u ∈ Set.Ioo (1/3:ℝ) (1/2), P₀.inner < u ∧ P₀.outer < u ∧
    ∀ M : ℕ, ∀ L ≥ (4096:ℝ), ∀ U ≥ L,
    let p := (M:ℝ)+4
    letI := sp.system.finite p
    let η₀ : Wide := ⟨0,le_rfl,zero_le_one⟩
    let a := Mobius.Table.unit/4
    let b := Mobius.Table.unit/2
    let β := (3:ℕ)^w
    ∃ d > p, ∃ P : ℝ, d < P ∧
    ∃ (_ : FiniteDimensional ℝ (low Q Δ P)) (n l : ℕ)
      (e : OrthonormalBasis (Fin n) ℝ (low Q Δ P))
      (q : OrthonormalBasis (Fin l) ℝ (sector sp.system sp.orthogonal P))
      (c : Fin n → Label a b →₀ ℝ), Experiment.Price.freeBook sp e c ∧ ∀ᶠ j : ℕ in atTop, 6 ≤ j ∧
      ∃ (v : Fin n → Mobius.Table.Outside →₀ ℝ)
        (tw : Grade.Template sp e q s.setup.orthonormalBasis a b L β j c v (((β:ℝ)^j)^d / ((β:ℝ)^j)^3))
        (t : Grade.Template sp e q s.setup.orthonormalBasis a b U β j c v (((β:ℝ)^j)^d / ((β:ℝ)^j)^3))
        (X₀ : Supply (Fin n) Q Δ p d u η₀)
        (J₀ : Calibration.High.Reprice.Transport tw.result.valid tw.result.bound tw.gain X₀),
      t.book = tw.book ∧ t.frame.ends = tw.frame.ends ∧
      t.frame.cost = tw.frame.cost ∧ t.gain.a = tw.gain.a ∧
      tw.PointRows ∧ tw.VacuumRow ∧ tw.spacious ∧ FieldFamily tw J₀ W ∧
      t.PointRows ∧ t.VacuumRow ∧ t.spacious ∧
      ∀ C₀ : ℝ, ∃ (X : Supply (Fin n) Q Δ p d u η₀)
        (J : Calibration.High.Reprice.Transport t.result.valid t.result.bound t.gain X),
        X.F.cost = max C₀ (t.gain.a * t.frame.cost) ∧
        X.F.period = (width (tri w) : ℝ) ∧ X.F.long = j ∧ X.F.protect = U ∧
        X.F.ends = t.book.ends ∧ Flow.Mark.Orbit.Invariant t.book ℝ ∧
        t.PointRows ∧ t.spacious ∧ (∃ k, X.F.ends.unit.val = (Slot.scale X.F k).val) ∧
        X.N = {t.tuning with normal := t.result.normal, vacuum := t.result.vacuum} ∧
        Shield.Spectator.Free.Prepared hν S p₀ X ∧
        Experiment.Price.Intertwined sp e X ∧ Experiment.Price.Embedded sp X ∧
        BaseTest X ∧ FieldFamily t J W ∧
        CertifiedScheduled t J w σ P₀ ρ T₁ hε
          (fun m => aux m ∧ Anchored t J hν S p₀ c₀ h ψ ξ τ g t₀ D ρ σ m) ∧
        ExactScheduled t J w σ P₀ ρ T₁ hε
          (fun m => aux m ∧ Anchored t J hν S p₀ c₀ h ψ ξ τ g t₀ D ρ σ m)


end Bare.Rooted.Stable.Spatial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
