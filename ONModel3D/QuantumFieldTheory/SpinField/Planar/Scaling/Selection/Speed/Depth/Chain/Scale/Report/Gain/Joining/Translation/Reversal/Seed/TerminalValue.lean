module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Nest

/-! The readout of one support uses only the restricted graph and the original forward test evaluated on its embedded states. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Filter Network Network.Flow MeasureTheory
open scoped Classical Topology
open Scaling.Selection.Letter.Period.Magnetic (N)
open Route.Trace (State Kernels record tracked measurable_tracked)
open Shield.Zoom (Columns)
open Translation (Tilt)

variable {κ : Type} {F : Frame κ} {η θ a : Wide} {u r C : ℝ}
    {A Z : Type} [Fintype A] [MeasurableSpace A] [Nonempty A]
    (T : Tilt A) (b₀ : Columns A F u r θ) (I : Type) (z : Z)
    {X U V Y : Finset Site} {t : ℝ} {l : ℕ}
open Route.Trace (nest measurable_nest)
variable [Fintype I] [DecidableEq I] [Fintype Z] {B K K₀ : ℝ} {W : Finset Site}
    (P : Kernels I Z F u r T.zone η θ B C K)
    (R : Reading (Label.State I Z F u r T.zone))
    (ha : η.val < a.val) (hb : a.val < θ.val)
    (hx : X ⊆ T.zone) (D : Record F (State I Z F u r X) a θ K₀ W)
    (s : Scope ((record P).tighten ha hb) D tracked tracked (nest hx) X)
    (hd : D.closed) (hu : U ⊆ T.zone)

def nestSignal (h : X ⊆ T.zone) : Reading (State I Z F u r X) :=
  fun b i => N.pre (nest h) (measurable_nest h) (signal T R b i)

omit [Fintype A] [Nonempty A] [Fintype I] [DecidableEq I] [Fintype Z] in
theorem nestSignal_value (h : X ⊆ T.zone) (b : Wide) (i : ℕ) (w : State I Z F u r X) :
    nestSignal T I R h b i w = R b i (Route.Trace.forget (nest h w)) := by
  rw [nestSignal,N.pre_apply,signal,N.pre_apply]

include s hd hu in
theorem local_signal (t : ℝ) :
    trialRead T b₀ z P R ha hb U t X =
      D.readPanel (localAtoms b₀ I z X (wordSlope T t) U) tracked measurable_tracked
        (nestSignal T I R hx) t X := by
  unfold trialRead raw readPanel panel divided
  refine tsum_congr fun j => congrArg (· * (t:ℂ)^j) ?_
  rw [nest_activation T b₀ I z P ha hb hx D s hd hu]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
