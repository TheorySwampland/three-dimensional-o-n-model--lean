module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Signal

/-! The placed columns are tested against conditional letter masses
on one common field. The complete activation account then follows
from the same finite trial used for the ordinary vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reversed

open Finset Network Network.Flow MeasureTheory Critical Reference
open Shield.Frontier.Letter.Activation
open Shield.Frontier.Letter.Activation.Record
open Shield.Frontier.Letter.Activation.Route.Trace
  (Kernels record tracked measurable_tracked forget measurable_forget)
open Shield.Zoom (Columns)
open Acceleration.Support (unit)
open Scaling.Selection.Letter.Period.Magnetic (N)
open UniqueCFT.Report (Law)
open Translation (Tilt)
open scoped Classical

variable {κ A I Z : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Fintype I] [DecidableEq I] [Fintype Z]
    {F : Frame κ} {η θ a b : Wide} {B C K u r τ L δ δ₀ c₀ : ℝ}
    {T : Tilt A} {Y : Sensor (Field 2) A} {μ : FieldLaw 2}
    (c : Columns A F u r θ) (z : Z)
    (P : Kernels I Z F u r T.zone η θ B C K)
    (G : Route.Body I Z F u r T.zone η θ B K)
    (f : Table.Map (Label.State I Z F u r T.zone))
    {Ω J V : Type} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
    [Fintype V] {ν : Measure Ω} [IsProbabilityMeasure ν] {Q : Ω → J → Law V}
    {q : Law (J → V)} {g : (J → V) → ℝ}

set_option maxHeartbeats 850000 in
def placed (hy : T.base = Y.draw μ)
    (he : ∀ s (hs : s ⊆ T.zone) (p : ↥s → A), N.eval _ (c.placed s p)
      (N.pre (embedWord I z hs) (measurable_embedWord z hs) (G.record.seed f θ)) =
      ∫ ω, ∏ i : ↥s, (Y.read ω i.val).mass (p i) ∂μ.toMeasure)
    (d : Crops (Route.Trace.record P) tracked (Label.start z,∅,Acceleration.Support.unit F u r T.zone))
    (ha : η.val < a.val) (hab : a.val < b.val) (hb : b.val < θ.val)
    (h : ∀ a i w f, N.eval _ ((Route.Trace.record P).run a i w) (N.pre forget measurable_forget f) =
      N.eval _ (G.record.run a i (forget w)) f)
    (hE : (G.record.tighten ha (hab.trans hb)).Decoupled (G.signal f) c₀ ν Q g)
    (hq : Shield.Frontier.Letter.Base ν Q q δ₀) (hg : ∀ i, g i ∈ Set.Icc 0 1)
    (ht : T.Disk δ L) (hz : |τ| < δ)
    (hc : TrialFee T c P ha hab hb δ₀ L τ) : Reversed T Y μ τ := by
  have ho := observes T c z G (entries T.base T.zone) f Subset.rfl
    (fun s hs p => (he s hs p).trans (partial_atom hy hs p).symm)
  exact trial hy ho (trial_signal T c z P G (G.signal f) ha hab hb _ d h hE hq hg
    Subset.rfl ht hz hc ho)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reversed
end
