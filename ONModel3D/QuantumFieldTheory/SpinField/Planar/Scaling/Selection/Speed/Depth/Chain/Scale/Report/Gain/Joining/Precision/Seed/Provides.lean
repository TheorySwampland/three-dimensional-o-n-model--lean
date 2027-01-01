module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Scheduled

/-! The band is chosen above the requested order. The starting
width is zero, while the two widths used for the trial are positive.
No compatible template needs to be supplied by the caller. -/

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

namespace Bare.Rooted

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

open Letter.Packet.Field.Annulus.Symmetry (fixedEigen sector fixedEigen_finite)

def Provides (Q : FieldLaw 2) (Δ σ : ℝ) (sp : Flow.Spectrum Q Δ)
    (P₀ : Calibration.Stationary.Support ψ f g D) (ρ : Group3 →* Equiv.Perm A)
    (T₁ : Reader (A × Tag.Bits)) {ε₁ : ℝ} (hε : 0 < ε₁) (aux : ℕ → Prop) : Prop :=
  ∃ u ∈ Set.Ioo (1/3:ℝ) (1/2), P₀.inner < u ∧ P₀.outer < u ∧
    ∃ (r : ℕ) (y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)),
    ∀ (M w : ℕ), 0 < w → ∀ L ≥ (4096:ℝ),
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
      (c : Fin n → Label a b →₀ ℝ), ∀ᶠ j : ℕ in atTop,
      ∃ (v : Fin n → Mobius.Table.Outside →₀ ℝ)
        (t : Grade.Template sp e q y a b L β j c v (((β:ℝ)^j)^d / ((β:ℝ)^j)^3))
        (X : Supply (Fin n) Q Δ p d u η₀)
        (J : Calibration.High.Reprice.Transport t.result.valid t.result.bound t.gain X),
        X.F.period = (3:ℝ)^w ∧ X.F.long = j ∧ X.F.protect = L ∧
        X.F.ends = t.book.ends ∧ Flow.Mark.Orbit.Invariant t.book ℝ ∧
        Scheduled t J w σ P₀ ρ T₁ hε aux

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
