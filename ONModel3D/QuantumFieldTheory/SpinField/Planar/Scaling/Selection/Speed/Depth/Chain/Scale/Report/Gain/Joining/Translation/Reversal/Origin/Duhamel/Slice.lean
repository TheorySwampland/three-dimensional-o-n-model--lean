module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Difference

/-! Use one analytic expansion of the global unmarked observation for every finite support, with the insertion radius independent of that support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel

open Finset Filter Network Network.Flow
open Scaling.Selection.Letter.Period.Magnetic (N)
open Precision.Shuffle (splitAt sign)
open Acceleration.Start (width width_lower width_upper)
open scoped Classical Topology

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {X : Finset Site} {B : ℝ}
    {D : Record F W η θ B X} {T U : Reading W} {x : ℕ → N W} {t z : ℝ} {m n : ℕ}

open Acceleration.Start.Transfer.RealArc (sample)
open Precision.Seed (Bare Mark)
open Joining.Translation.Reversal.Origin (onChart)
variable {r u : ℝ}
    (hf : 1 ≤ F.protect) (hu : u ≤ 1) (o : F.Tables) (y : ℝ → Table.Map F.Tone)

def lift (r : ℝ) (X : Finset Site) (η a : Wide) :
    Table.Map Flow.Family →L[ℝ] Table.Map (Mark F u r X) :=
  (N.pre Prod.snd measurable_snd).comp (Arc.change hf hu r X η a)

def slice (r : ℝ) (X : Finset Site) (η : Wide) : Reading (Mark F u r X) :=
  fun a j => lift hf hu r X η a (Arc.coeff 0 (Acceleration.Start.Transfer.RealArc.sample F o η y) j)

theorem slice_scaled (L : Bare F u r X η θ B) :
    (marked L).Scaled (slice hf hu o y r X η) := by
  constructor
  intro a b ha hab _ j w
  change Slot.price F a.val w.2.val * _ = Slot.price F b.val w.2.val * _
  rw [slice,slice,lift,lift,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    N.pre_apply,N.pre_apply,Arc.change_value hf hu ha,Arc.change_value hf hu (ha.trans hab)]

theorem slice_zero {η : Wide} (hs : AnalyticAt ℝ (Acceleration.Start.Transfer.RealArc.sample F o η y) 0) (a : Wide) :
    slice hf hu o y r X η a 0 = markedChart hf hu o y r X η a 0 := by
  rw [slice,Arc.zero hs]
  rfl

theorem common_price {η : Wide} (hs : AnalyticAt ℝ (Acceleration.Start.Transfer.RealArc.sample F o η y) 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ (r : ℝ) (X : Finset Site) (a : Wide),
      (Summable fun j => ‖t^j • slice hf hu o y r X η a j‖) ∧
      forecast (slice hf hu o y r X η) a t = markedChart hf hu o y r X η a t := by
  have he := Arc.expands hs
  filter_upwards [he,he.absolute] with t ht ha r X a
  let g := lift hf hu r X η a
  constructor
  · refine Summable.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => ?_) (ha.mul_left ‖g‖)
    rw [slice,← map_smul]
    exact g.le_opNorm _
  unfold forecast
  rw [zero_add] at ht
  refine HasSum.tsum_eq ?_
  exact (ht.mapL g).congr_fun fun i => (map_smul g (t^i) _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel
end
