module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Construct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Print
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Nil
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Probe.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.Pairing

/-! Agreement of the ordinary table with the stationary chart on every proper word,
including those whose contact or bulk replacement changes the set of legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Origin

open Network Network.Flow
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic.Germ (specialize)
open Letter.Period.Magnetic.Short.Free (Fields)
open Network.Flow.Mark (Book)
open Precision.Seed.Bare.Rooted (ChartPrint)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ α : ℝ} {m r : ℕ} {v : Letter.Packet.Field.Model Q Δ m A}
    {s : Setup v r} {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    (U : Fields a α) {κ : Type} [Fintype κ] {F : Frame κ}
    {o : F.Tables} {t : Grade.Gain F o} {η : Wide}
    {D : Module.End (MvPowerSeries (Fin r) ℝ) (κ → MvPowerSeries (Fin r) ℝ)}
    {X : Flow.Family → MvPowerSeries (Fin r) ℝ} {b : Book κ}
    {x : (Fin r → ℝ) → Table.Map F.Tone}
    (hf : Fit F) (hX : b.Printed U.form D F X)
    (hx : ∀ j, ChartPrint t a.drift X j η x) {w : Flow.Family}

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 4096

include hf hX hx

theorem printed_datum (hw : Room.Proper F w) :
    Grade.Realizes a.drift (X w) (Mark.datum o η (t.down ∘ x) w) := by
  have ha := (t.down.analyticAt _).comp (hx 0).analytic
  refine Grade.Realizes.of_sample (Mark.datum_analytic o η ha w) fun j => ?_
  exact ((U.reduced j).printed hX w hw.legal hw.tuned).trans
    (U.printed j (o := o) (η := η) hf hX ha (hx j).ordinary w hw.legal hw.tuned).symm

theorem printed_derivative {γ : ℝ → Fin r → ℝ} (hγ : AnalyticAt ℝ γ 0) (h₀ : γ 0 = 0)
    {M : ℕ} {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet 1}
    (hp : Probe.Sampled γ ψ) (hw : Room.Proper F w) :
    top 0 (Jet.dot 0 (specialize ψ (X w))) =
      deriv (fun z => Start.Contact.raw F o η ((t.down ∘ x) ∘ γ) z w) 0 := by
  have hd := printed_datum U hf hX hx hw
  have he := hd.1.comp_of_eq hγ h₀
  rw [hp hd,Probe.jet_deriv he,Probe.jet_top,Shield.Frontier.Letter.Activation.Record.Arc.zero he.deriv]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Origin
end
