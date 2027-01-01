module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Reserved
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Stable.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.ExactBlock

/-! Use the exact price column at every scheduled depth and retain the original period equation. -/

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

variable (Z₀ : A × Tag.Bits → Mass X.F u)

def ExactSchedule (hw : μ.val < θ.val) (hθ : θ.val ≤ 1/10) (M w ℓ : ℕ) (H δ : ℝ)
    (R : Replacement X.F u Δ σ) (ρ : Group3 →* Equiv.Perm A) (Y : A × Tag.Bits → Mass X.F u)
    (hσ : 0 < σ) (hε : 0 < ε) (l₀ b₀ : ℝ)
    (K : ∀ m, Reference.Channel (width m) (A × Tag.Bits))
    (hi : ∀ m, Meet.Mixing.Interior (K m)) (aux : ℕ → Prop) : Prop :=
  let X₀ := X.atWidth μ (hw.le.trans hθ)
  let d₁ := (scale X.F ℓ).val
  let B := X.F.ratio.val
  ∃ (T : ℝ) (hT : 1 ≤ T), ∃ j i, ∃ C ≥ (1:ℝ), ∃ f : ℕ → ℝ, ∀ᶠ a in atTop,
    ∃ z : Lag.Collar X.F u d₁ (d₁*δ/10) a, ∃ P₁ D, ∀ᶠ n in atTop,
      let m := level X₀ (tri w) (a+n)
      ∃ g : Cluster.Scheme X.F u d₁ H δ m a,
        Euclidean.BlockDepth X₀ z M m n C P₁ D ∧ Turn.Reserved X₀ z m n C P₁ D ∧
        Acceleration.rate (B^(a+n)) D d ∈ Set.Ioo (0:ℝ) (((width m:ℝ)^(M+1))⁻¹) ∧
        i < a+n+ℓ ∧ d₁/(width m:ℝ) * B^(a+n+ℓ-i) = (scale X.F i).val ∧
        aux m ∧ ExactBlock t J Z₀ hw hθ R Tag.mark (bits ρ) Y hσ hε (one_pos.trans_le hT)
          l₀ b₀ g j i n C D (f (a+n)) (K m) (hi m)

end Bare.Rooted.Stable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
