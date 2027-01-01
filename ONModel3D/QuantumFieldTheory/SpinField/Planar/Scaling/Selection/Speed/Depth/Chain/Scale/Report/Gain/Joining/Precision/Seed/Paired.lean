module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice.Width

/-! Both ordinary and high arcs can be read directly on the weak
slice. Their images at the strong width come from one relaxed input. -/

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

variable {A : Type} [Fintype A] {m a j i b k ℓ n : ℕ} {H δ C T σ D : ℝ}

theorem paired_widths (hw : μ.val < θ.val) (hθ : θ.val ≤ 1/10)
    {x : ℝ → Table.Map t.frame.Tone}
    (h₀ : x 0 = t.frame.slice t.gain.sheet μ.width) (hx : AnalyticAt ℝ x 0) :
    let X₀ := X.atWidth μ (hw.le.trans hθ)
    let ζ := t.frame.widen μ.val θ.val ∘ x
    Start.Local.Repricing t.frame X₀.F t.gain.a μ t.result.table X₀.o
      (t.gain.down ∘ x) (J.move ∘ x) ∧
    t.frame.widen μ.val θ.val ∘ (t.gain.down ∘ x) = t.gain.down ∘ ζ ∧
    X.F.widen μ.val θ.val ∘ (J.move ∘ x) = J.move ∘ ζ := by
  intro X₀ ζ
  exact ⟨graded_curve (J.atWidth t.result.solution.steady μ (hw.le.trans hθ)) h₀ hx,
    funext fun r => (t.gain.down_widen hw.le (x r)).symm,
    funext fun r => (J.move_widen t.result.solution.steady hw.le (x r)).symm⟩

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
