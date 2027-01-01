module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Stable.Cutoff
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice.Localize
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Stable.Substitute

/-! A single finite chart is valid at every radius allowed by its room and placement. The outer frame and all measured prices are unchanged. -/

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


open UniqueCFT.Rigidity.Arc (RealJet QuotientRing)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Period.Magnetic.Recovery (exteriorRead)

variable {M n j k : ℕ} {σ : ℝ}
    {D : Module.End (MvPowerSeries (Fin r) ℝ) (κ → MvPowerSeries (Fin r) ℝ)}
    {Y : Flow.Family → MvPowerSeries (Fin r) ℝ}
    {x : (Fin r → ℝ) → Table.Map t.frame.Tone}


variable {u₀ : ℝ} (h : Slot.Room X.F u₀ η (X.F.ratio.val^3)) (c : Slot.Placement X.F u₀)

theorem FieldChart.restrict (hc : FieldChart t J W D Y M μ x) :
    FieldChart t (J.restrict h c) W D Y M μ x :=
  ⟨⟨hc.1.weak,hc.1.strong,hc.1.moved,hc.1.trace⟩,hc.2⟩

theorem FieldChart.room_print (hc : FieldChart t J W D Y M μ x)
    (hw : μ.val ≤ θ.val) :
    let ζ := X.F.widen μ.val θ.val ∘ (J.move ∘ x)
    ζ 0 = X.F.slice X.o θ.width ∧
      (∀ z, Mark.gram X.F (W.jet M) (Fields.dual a M D z) = z) ∧
      t.book.Printed (W.jet M) (Fields.dual a M D) X.F (fun w =>
        (X.m.a⁻¹)^count w.2 • (Mark.Trace.jet a.drift M).diagram X.o θ ζ w) := by
  intro ζ
  obtain ⟨hz,_,hp⟩ := hc.2 θ hw
  obtain ⟨hgram,hprinted⟩ := reframe J.period J.long J.protect J.ends hp
  rw [← J.price] at hprinted
  refine ⟨?_,?_,hprinted⟩
  · rw [show ζ = _ from hc.1.moved θ hw,Function.comp_apply,(hc.1.strong θ hw).base]
    exact J.initialAt t.result.solution.steady θ
  intro z
  rw [hgram,hz]


end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
