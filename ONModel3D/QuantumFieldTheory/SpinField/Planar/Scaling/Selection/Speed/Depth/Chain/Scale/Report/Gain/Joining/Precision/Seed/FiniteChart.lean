module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Representative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Recovered

/-! The analytic chart is chosen on the marked sheet before choosing
a direction or a block. Each larger slice reads the same reduced word
after removal of the mark price. -/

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

structure FiniteChart (Z : Fin r → MvPowerSeries (Fin r) ℝ)
    (Y : Flow.Family → MvPowerSeries (Fin r) ℝ) (M : ℕ) (μ : Wide)
    (x : (Fin r → ℝ) → Table.Map t.frame.Tone) : Prop where
  weak : ChartPrint t.gain Z Y M μ x
  strong : ∀ θ : Wide, μ.val ≤ θ.val →
    ChartPrint t.gain Z Y M θ (t.frame.widen μ.val θ.val ∘ x)
  moved : ∀ θ : Wide, μ.val ≤ θ.val →
    X.F.widen μ.val θ.val ∘ (J.move ∘ x) =
      J.move ∘ (t.frame.widen μ.val θ.val ∘ x)
  trace : ∀ θ : Wide, μ.val ≤ θ.val →
    ∀ w : Flow.Family, Legal t.frame.protect t.frame.ratio.val w.2 → t.frame.Tuned w →
      (t.gain.a⁻¹)^count w.2 • (Mark.Trace.jet Z M).diagram X.o θ
        (X.F.widen μ.val θ.val ∘ (J.move ∘ x)) w =
        if w.1 = 0 then 1 else Profile.reduce Z M
          (Y (shrink t.frame.ratio.val t.frame.period t.frame.period_pos w))

theorem finite_chart (h : ChartPrint t.gain Z Y M μ x) : FiniteChart t J Z Y M μ x := by
  have hs := t.result.solution.steady
  have he (θ : Wide) (hθ : μ.val ≤ θ.val) :
      X.F.widen μ.val θ.val ∘ (J.move ∘ x) =
        J.move ∘ (t.frame.widen μ.val θ.val ∘ x) :=
    funext fun y => (J.move_widen hs hθ (x y)).symm
  refine ⟨h,fun _ hw => h.widen hs hw,he,?_⟩
  intro θ hθ w hl ht
  rw [he θ hθ]
  exact recovered_word J hs (h.widen hs hθ) w hl ht

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
