module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Chosen.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Active.Secured

/-! Use the original lattice evidence to anchor the same priced display at both specified widths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit

open Filter Network Network.Flow Acceleration
open Network.Eliminate (low Label)
open Calibration.High (Supply)
open Calibration.High.Reprice (Transport)
open Network.Flow.Slot (Mass scale)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open UniqueCFT.Report (Law)
open Letter.Period.Magnetic Letter.Period.Magnetic.Initial
open Critical MeasureTheory NonGaussian Stress Reference
open scoped Classical Topology
open Precision.Seed.Bare.Rooted
open Precision.Seed.Bare.Rooted.Stable
open Letter.Packet.Field.Annulus.Symmetry (fixedEigen sector)
open Gain.Ladder (tri width_tri)
open Letter.Packet.Field (Model)
open Letter.Period.Magnetic.Short.Free (Fields)

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 2200000
set_option maxRecDepth 6144

variable {Q : FieldLaw 2} {Δ : ℝ} {sp : Spectrum Q Δ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {hν : IsFreeBoundaryState betaChi ν} {p₀ : RealTest}
    {w r M : ℕ} {L U C₀ : ℝ}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {ψ : RealTest} {i j n : ℕ} {f : Piece.Row i j → RealTest}
    {g : ↥(box n) → RealTest}
    {D : (Tag.Slot (Piece.Row i j) ↥(box n) → ℝ) → Law (A × Tag.Bits)}
    {e₀ : Tag.Gain} {R₀ : Tag.Vector (Piece.Row i j) → Law A}
    {ε₀ d₂ ε ξ τ t₀ σ : ℝ} {c₀ : Spacing} {h : Tag.Fits ν ε₀ f R₀ e₀ d₂}
    {ρ : Group3 →* Equiv.Perm A}
    {P₀ : Calibration.Stationary.Support ψ f g D}
    {T₁ : Reader (A × Tag.Bits)} {hε : 0 < ε}
    {v₀ : Model Q Δ (tri w) (A × Tag.Bits)}
    {s : Chain.Scale.Cap.Physical.Stationary v₀} {W : Fields s.coordinates (Δ+2*σ)}
    {aux : ℕ → Prop}

open Letter.Packet.Field.Symmetry (Compatible)

variable (B : Display hν S p₀ sp y M w L U C₀) {μ θ : Wide}

open Chain.Scale.Cap.Physical (CanChoose)
open Chain.Lookup.Symmetry.Interval.Leg (Evidence)
open Equator.Law (dimension)

variable {hS : IsRawField S} {ε₁ θ₀ δ₀ α γ η₁ : ℝ} {hψ : Stair.Interior ψ}

theorem Display.anchored_at (hg : Spatial.CertifiedGenerates Q Δ σ sp P₀ ρ T₁ hε
    (Evidence hν hS p₀ Q Δ c₀ h hψ ρ ξ θ₀ δ₀ τ α γ t₀ g D η₁ σ))
    (hc₀ : CanChoose ν S p₀ ε₁) (he : ε₀ ≤ ε₁) (hp : p₀ ≠ 0)
    (hw₀ : Equator.Rigid.Measured ν S p₀) (hQ : Q ∈ clusterLaws ν S p₀)
    (hΔ : Δ = dimension p₀ Q) (hσ : 0 < σ) (hgap : Δ + 4*σ < 3/2)
    (hl₀ : low Q Δ (Δ+4*σ) = low Q Δ Δ)
    (hi : P₀.inner < B.u) (ho : P₀.outer < B.u)
    (hμ : 0 < μ.val) (hh : μ.val = θ.val/2) (hw : μ.val < θ.val) (hθ : θ.val ≤ 1/10)
    (hl : Placement.loss B.X.F θ.val ≤ σ) :
    ∃ v ∈ Set.Ioo P₀.outer B.u, ScheduleAt B.t B.J w σ P₀ ρ T₁ hε
      (fun m => Evidence hν hS p₀ Q Δ c₀ h hψ ρ ξ θ₀ δ₀ τ α γ t₀ g D η₁ σ m ∧
        Anchored B.t B.J hν S p₀ c₀ h ψ ξ τ g t₀ D ρ σ m) v hw hθ := by
  exact B.schedule_at hg hi ho hgap (fun _ ev => Experiment.Price.compatible ev)
    _ (fun _ ev => anchored_of_evidence B.t B.J ev hc₀ he hp hw₀ hQ hΔ hσ hgap hl₀ B.ends)
    hμ hh hw hθ hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
