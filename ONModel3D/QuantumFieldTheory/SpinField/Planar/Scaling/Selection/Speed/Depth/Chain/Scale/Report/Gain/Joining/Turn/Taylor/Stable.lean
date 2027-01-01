module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Taylor.Widened

/-! The stationary price, the moving contact calibration and the
positive-width branch use one witnessed column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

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

open Precision.Seed Precision.Seed.Bare Precision.Seed.Bare.Rooted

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
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

variable {A : Type} [Fintype A] [MeasurableSpace A] {M : ℕ} {P₁ : ℝ} {m a j i b k ℓ n : ℕ} {H δ C T σ D : ℝ}

open Recovery.Letter.Restart.Symmetry (Group3)
open Letter.Period.Magnetic.Report (Step)
open Letter.Period.Magnetic.Initial
open Slot (Mass scale)

theorem accept (hw : μ.val < θ.val) (hθ : θ.val ≤ 1/10)
    {s : Acceleration.Menu.Signal A X.F u Δ σ}
    {h : Slot.Room X.F u θ (X.F.ratio.val^3)}
    (z : Acceleration.Menu.Column (X.atWidth μ (hw.le.trans hθ)) s h hw.le
      (Slot.scale X.F ℓ).val m j i b k C T)
    (g : Acceleration.Cluster.Scheme X.F u (Slot.scale X.F ℓ).val H δ m a)
    {K : Word A m → Law A} {U : Table.Map X.F.Tone → A → Slot.Mass X.F u}
    {Θ : Type} [Fintype Θ] {S : Step X.F u Δ σ m A Θ}
    {ρ : Group3 →* Equiv.Perm A} {Y : A → Mass X.F u}
    (w : Lag.Collar X.F u (scale X.F ℓ).val ((scale X.F ℓ).val*δ/10) a)
    (hd : Euclidean.BlockDepth (X.atWidth μ (hw.le.trans hθ)) w M m n C P₁ D)
    (hD : Draw.Prepared (X.atWidth μ (hw.le.trans hθ)) z w n P₁ D)
    (hs : S.Branch (Orbit.project ρ) Y U) (hη : S.η = θ)
    (hb : S.op.base = X.F.slice X.o θ.width) :
    let X₀ := X.atWidth μ (hw.le.trans hθ)
    Priced X₀ z g n D hw K U ∧ AnalyticPrice X₀ z g M n P₁ D hw K U ∧
    ∀ x : ℝ → Table.Map t.frame.Tone,
      x 0 = t.frame.slice t.gain.sheet μ.width → AnalyticAt ℝ x 0 →
    ∀ v : ℝ → Fin r → ℝ, AnalyticAt ℝ v 0 →
    let ζ := t.frame.widen μ.val θ.val ∘ x
    ∃ f : ℝ → Coefficients.Values X.F,
      PeriodReadout t.result.solution (t.room X.h.lower X.h.upper hθ)
        (t.placement u X.h.lower) (Grade.Fixed.spread sp e q) X.F X.o t.gain.a
        (t.gain.down ∘ ζ) (J.move ∘ ζ) v f ∧
      Driven X₀ z g n D hw K U t.gain.one (J.move ∘ x) f ∧
      AnalyticDrive X₀ z g M n P₁ D hw K U t.gain.one (J.move ∘ x) f := by
  have hp := Precision.Seed.Bare.Rooted.priced (X.atWidth μ (hw.le.trans hθ)) z g w hd hw
    hs hη hb K
  have hz := analytic_price (X.atWidth μ (hw.le.trans hθ)) z g w hd hD hw hs hη hb K
  exact ⟨hp,hz,fun _ h₀ hx _ hv => positive_analytic t J hw hθ z g hp hz h₀ hx hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
