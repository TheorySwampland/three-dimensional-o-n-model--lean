module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Daughter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Iterate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Realization

/-! The stationary field equation holds simultaneously at all translated sites after every finite number of dilations. The exceptional set is independent of the observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw

open Finset MeasureTheory Reference Critical
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Recovery.Layer.Band
open Recovery.Layer.Band.Tree (child)
open scoped Classical

variable {B : Type} [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {m : ℕ} {L : Experiment.Layout m} {i k : ℕ}
open Stress
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Scaling.Selection.Letter.Packet.Field (Realizes)
open Scaling.Selection.Letter.Packet.Sensor (D preserving)
variable {K : Channel (width m) B} {q : Letters B} {W : Reader B}
    {μ : FieldLaw 2} {a Δ : ℝ} (hc : Meet.Mixing.Interior K)
    (hw : Realizes μ Δ K q W a) (hμ : ConformalLaw μ Δ)

omit [Nonempty B] in
include hw hμ in
theorem iterate_sensor (n : ℕ) :
    ∀ᵐ ω ∂μ.toMeasure, (Tree.push (Meet.Terminal.rule hc))^[n]
      (W.sensor.read ((D Δ m)^[n] ω)) = W.sensor.read ω := by
  induction n with
  | zero => exact .of_forall fun _ => rfl
  | succ n ih =>
    filter_upwards [hw.translated hμ,(preserving hμ m).quasiMeasurePreserving.ae ih]
      with ω hω h'
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply,h',
      Scaling.Selection.Letter.Packet.Field.push hc]
    exact (funext hω).symm

omit [Nonempty B] in
include hw hμ in
theorem inner_sensor (k : ℕ) :
    ∀ᵐ ω ∂μ.toMeasure, (Tree.push (Meet.Terminal.rule hc))^[k+1]
      (W.sensor.read ((D Δ m)^[k+2] ω)) = W.sensor.read (D Δ m ω) := by
  filter_upwards [(preserving hμ m).quasiMeasurePreserving.ae
    (iterate_sensor hc hw hμ (k+1))] with ω h
  rw [Function.iterate_succ_apply (D Δ m)]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw
end
