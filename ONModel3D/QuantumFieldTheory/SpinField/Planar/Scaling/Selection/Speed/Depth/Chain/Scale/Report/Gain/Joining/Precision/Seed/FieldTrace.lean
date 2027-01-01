module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.FieldPrint

/-! The ordinary and compensated charts read the same stationary
jet after the bounded inverse mark price is applied. The Gram inverse
is the reduction of the original formal dual. -/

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

open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Short.Free (Fields)
open Letter.Packet.Field.Low (Setup)
open MvPowerSeries

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m : ℕ} {v : Letter.Packet.Field.Model Q Δ m A} {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {α : ℝ} (W : Fields a α)

local notation "R" => MvPowerSeries (Fin r) ℝ
variable {M : ℕ}

local notation "φ" => Mark.Trace.jet a.drift M

theorem FieldPrint.trace {D : Module.End R (κ → R)} {Y : Flow.Family → R}
    {x : (Fin r → ℝ) → Table.Map t.frame.Tone} (h : FieldPrint t W D Y)
    (hx : FiniteChart t J a.drift Y M μ x) (hw : μ.val ≤ θ.val) :
    let ξ := t.frame.widen μ.val θ.val ∘ x
    let ζ := X.F.widen μ.val θ.val ∘ (J.move ∘ x)
    (∀ z, Mark.gram t.frame (W.jet M) (Fields.dual a M D z) = z) ∧
    t.book.Printed (W.jet M) (Fields.dual a M D) t.frame
      ((φ).diagram t.result.table θ (t.gain.down ∘ ξ)) ∧
    t.book.Printed (W.jet M) (Fields.dual a M D) t.frame
      (fun w => (t.gain.a⁻¹)^count w.2 • (φ).diagram X.o θ ζ w) := by
  intro ξ ζ
  have hs := hx.strong θ hw
  have ha : AnalyticAt ℝ (t.gain.down ∘ ξ) 0 :=
    (t.gain.down.analyticAt _).comp hs.analytic
  have ht := W.printed M (o := t.result.table) (η := θ) t.result.valid.fit h.words ha hs.ordinary
  refine ⟨W.inverse_jet M h.dual,ht,?_⟩
  have he : (fun w : Flow.Family => (t.gain.a⁻¹)^count w.2 • (φ).diagram X.o θ ζ w) =
      (φ).diagram t.result.table θ (t.gain.down ∘ ξ) := by
    unfold ζ
    rw [hx.moved θ hw]
    exact funext (J.diagram_recovered (φ) t.result.solution.steady θ hs.analytic)
  rw [he]
  exact ht

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
