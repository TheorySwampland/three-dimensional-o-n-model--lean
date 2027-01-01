module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Gain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Colors
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Jet.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Limit
import Mathlib.Tactic.Linarith

/-! Transport the actual compensated high chart to the satellite measurements and recover both physical weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap unitTest)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet RealJet)
open Module MvPowerSeries Finset Filter
open LocalTest (regular blend)
open Selection.Return.Local
open scoped Classical Topology


open Network Network.Flow
open Module
open Network.Flow.Mark (Book Space Trace view)
open Letter.Period.Magnetic.Short.Free (Fields)
open Letter.Period.Magnetic.Short (Cloud locations)
open Slot (Mass Room)
open UniqueCFT.Rigidity.Arc (realForm)
open Recovery.Local.Link (Sheet)
open Full (testAt normal_test)
open QFTInfra.Foundation (Point)

open Planar.Recovery.Letter
open Planar.Recovery.Letter.Restart.Symmetry (Group3 bits)
open Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg (entry)
open Speed.Depth.Radial.Magnetic.Word.Seed (physical mark shifted above remainder)
open Letter.Period.Magnetic.Short.Spin (Prepared label advances)
open MeasureTheory


open Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High (Supply)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply (Gap)
open Network.Eliminate (low)
open Letter.Packet.Field.Low (Outer)
open Letter.Period.Magnetic.Germ (specialize)
open Selection.Return.Local.Response (lower Moves)
open Slot (scale)
open Cylinder (extent)
open Mark.Book (Remote)

variable {A κ : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m (A × Tag.Bits)}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {σ d q L₀ : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ L₀)]
    (X : Supply κ Q Δ L₀ d q η) (hd : 3 ≤ d)
    (W : Fields a (Δ+2*σ)) (hg : Gap σ Q Δ d) (hσ : Δ+2*σ ≤ 3) (sp : Flow.Spectrum Q Δ)
    {p n M : ℕ} {hn : n ≤ M} {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n}
    {y : (Fin r → ℝ) → Table.Map X.F.Tone} (S : Sheet hn ψ X.h X.o y)
    {ρ : Group3 →* Equiv.Perm A} (hs : v.U.letter = bits ρ)
    {U : Values n (A × Tag.Bits → Mass X.F q)}
    (hU : ∀ i, Initial.Orbit.project v.U.letter (U i) = U i)
    {b : Mark.Book κ}
    {D : Module.End (MvPowerSeries (Fin r) ℝ) (κ → MvPowerSeries (Fin r) ℝ)}
    (hy : y 0 = X.base) (hends : X.F.ends = b.ends)
    (hinv : Mark.Orbit.Invariant b (Letter.Period.Separated.Quotient a.drift M))
    (hgram : ∀ z, Mark.gram X.F (W.jet M) (Fields.dual a M D z) = z)
    (hpr : b.Printed (W.jet M) (Fields.dual a M D) X.F
      (fun w => (X.m.a⁻¹)^count w.2 • (Mark.Trace.jet a.drift M).diagram X.o η y w))
    (hp : 0 < p) (hB : X.F.ratio.val^p = (width m:ℝ))

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1024

open Speed.Depth.Radial.Magnetic.Word.Seed (mark)

include hd hg hσ sp hs hU hy hends hinv hgram hpr hp hB in
theorem supply :
    ∃ b : Beam X.h S.probes U (mark v), Weights W S b p := by
  have hc := X.charge_jet hd W hg hσ sp hn ψ S.analytic hy hpr
  have hv := X.field_substitute hd W hg hσ sp hn ψ S.analytic hy hends hinv hgram hpr hp
    (show X.F.ratio.val^p = (width m : ℝ)^1 by rw [pow_one,hB]) Nat.one_pos
  have h₀ : ∀ j, Mark.Orbit.project (colorJet U (mark v) j) = colorJet U (mark v) j := by
    rw [hs] at hU
    exact Full.fixed_colors ρ U hU (Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.entry v.system v.W 0 0)⁻¹
  let b := compensated X hn ψ y sp hg 1 U (mark v) a.experiment.zero S.analytic hy h₀ hv
  exact ⟨b,hB,hc.1,hc.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
