module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.FiniteChart

/-! For every finite order the ordinary response equations supply
one analytic chart on the measured graded template. Its shadow on
the high panel uses the already chosen linear change of cost. -/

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

open Letter.Period.Magnetic.Print (scaled)
open Speed.Depth.Radial.Magnetic.Word
open MvPowerSeries

variable {Z I : Fin r → MvPowerSeries (Fin r) ℝ}
    {Y : Flow.Family → MvPowerSeries (Fin r) ℝ} {M : ℕ}
    {x : (Fin r → ℝ) → Table.Map t.frame.Tone}

theorem reconstruct_chart (hz : ∀ i, constantCoeff (Z i) = 0)
    (hY : ∀ (v : Wide) i, constantCoeff (scaled t.frame Y v.val i) =
      t.frame.slice t.result.table v.width i)
    (hd : let _ : Nonempty κ := t.nonempty
      ∀ n, ∃ W, Joint.Arc.Bare t.result.solution Z I Y n W)
    (hμ : 0 < μ.val) (hu : μ.val ≤ 1/10) (M : ℕ) :
    ∃ x, FiniteChart t J Z Y M μ x := by
  let _ : Nonempty κ := t.nonempty
  obtain ⟨d⟩ := t.weighted
  obtain ⟨x,hx,_⟩ := representative d hz hY hd hμ hu M
  exact ⟨x,finite_chart t J hx⟩

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
