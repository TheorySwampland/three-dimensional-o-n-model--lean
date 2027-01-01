module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Paired

/-! Use a curve based at the positive weak width. No extension to
the original width of the template transport is needed. -/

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

theorem positive_trial (hw : μ.val < θ.val) (hθ : θ.val ≤ 1/10)
    {s : Menu.Signal A X.F u Δ σ}
    {h : Slot.Room X.F u θ (X.F.ratio.val^3)}
    (z : Menu.Column (X.atWidth μ (hw.le.trans hθ)) s h hw.le
      (Slot.scale X.F ℓ).val m j i b k C T)
    (g : Cluster.Scheme X.F u (Slot.scale X.F ℓ).val H δ m a)
    {K : Word A m → Law A} {U : Table.Map X.F.Tone → A → Slot.Mass X.F u}
    (hz : Priced (X.atWidth μ (hw.le.trans hθ)) z g n D hw K U)
    {x : ℝ → Table.Map t.frame.Tone}
    (h₀ : x 0 = t.frame.slice t.gain.sheet μ.width) (hx : AnalyticAt ℝ x 0)
    {v : ℝ → Fin r → ℝ} (hv : AnalyticAt ℝ v 0) :
    let ζ := t.frame.widen μ.val θ.val ∘ x
    ∃ f : ℝ → Coefficients.Values X.F,
      PeriodReadout t.result.solution (t.room X.h.lower X.h.upper hθ)
        (t.placement u X.h.lower) (Grade.Fixed.spread sp e q) X.F X.o t.gain.a
        (t.gain.down ∘ ζ) (J.move ∘ ζ) v f ∧
      Driven (X.atWidth μ (hw.le.trans hθ)) z g n D hw K U t.gain.one (J.move ∘ x) f := by
  obtain ⟨hr,hl,hh⟩ := paired_widths t J hw hθ h₀ hx
  obtain ⟨f,hf,hd⟩ := Priced.readout (X.atWidth μ (hw.le.trans hθ)) z g hz t.result.solution
    t.result.data (t.room X.h.lower X.h.upper hθ) (t.placement u X.h.lower)
    (Grade.Fixed.spread sp e q) t.gain.one hr v hv
  refine ⟨f,?_,hd⟩
  erw [← hl,← hh]
  exact hf

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
