module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Initial.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Scalar

/-! The free and priced trials use one actual forward signal. Its scalar may vary with the real sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Filter Network Network.Flow MeasureTheory
open scoped Classical Topology
open Scaling.Selection.Letter.Period.Magnetic (N)
open Route.Trace (State Kernels record tracked measurable_tracked forget measurable_forget)
open Shield.Zoom (Columns)
open Acceleration.Support (unit)
open Translation (Tilt)
open Real (exp)

variable {κ : Type} {F : Frame κ} {η θ a b : Wide} {B : ℝ}
    {A I Z : Type} [Fintype A] [MeasurableSpace A] [Nonempty A]
    [Fintype I] [DecidableEq I] [Fintype Z]
    {u r C K : ℝ} (Z₀ : Tilt A) (b₀ : Columns A F u r θ) (z : Z)
    (P : Kernels I Z F u r Z₀.zone η θ B C K)
    (R : Reading (Label.State I Z F u r Z₀.zone))
    {t L δ : ℝ} {U X : Finset Site}
    (d : Crops (record P) tracked (Label.start z,∅,unit F u r Z₀.zone))
    (hη : η.val < b.val) (hb : b.val < θ.val)

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000


open Translation.Reversal.Direct.Stack (erased product Same read project Symmetric)
open Translation.Reversal.Normalize (total)
open Acceleration.Register (Packet support)
open Acceleration.Start (includeCell)
open Shield.Final.Frozen (Row)

variable {v H τ : ℝ} {m a₀ : ℕ} (g : Acceleration.Cluster.Scheme F v r H τ m a₀)
    (hu : u ≤ v) (o : F.Tables) (curve : ℝ → Table.Map F.Tone)
    (x : Row F v r) {α : ℂ} (ht : Z₀.Disk δ L) (hz : |t| < δ)
    (hc : (((record P).tighten hη hb).majorant
      (exp θ.val*seedCost (∑ i, ‖b₀.column i‖) L)^2)*|t| ≤ 1/2)

local notation "sample₀" => Acceleration.Start.Transfer.RealArc.sample F o η curve t
local notation "observation₀" => Arc.unmarked g.protect
  (hu.trans (g.small.le.trans (by norm_num))) r Z₀.zone I Z η o curve b t
local notation "trial₀" => trialRead Z₀ b₀ z P R hη hb U t
local notation "graph₀" => unmarkedGraph Z₀ b₀ z P hη hb U t

open Reference (entries)
variable [MeasurableSingletonClass A]
    (ha : η.val < a.val) (hab : a.val < b.val)
    (x₀ : Row F v r) (G G₀ : ℂ → Finset Site → ℂ)

include d ht hz hc in
theorem TrialSignal.pair_graph
    (hsig : TrialSignal Z₀ b₀ z P R ha hab hb (entries Z₀.base Z₀.zone) Z₀.zone t)
    (hG : ∀ V, ∀ hV : Packet H V, Acceleration.Register.support V ⊆ Z₀.zone →
      G t (Acceleration.Register.support V) = ↑(Translation.Reversal.Direct.Stack.read g η hV sample₀ x))
    (hF : ∀ V, ∀ hV : Packet H V, Acceleration.Register.support V ⊆ Z₀.zone →
      G₀ t (Acceleration.Register.support V) = ↑(Translation.Reversal.Direct.Stack.read g η hV sample₀ x₀))
    (hp : ∀ V, ∀ hV : Packet H V, ∀ hX : Acceleration.Register.support V ⊆ Z₀.zone,
      Same η (erased η hη.le hu (unmarkedGraph Z₀ b₀ z P hη hb Z₀.zone t (Acceleration.Register.support V)))
        (includeCell F r le_rfl hX (product g η hV x)))
    (hf : ∀ V, ∀ hV : Packet H V, ∀ hX : Acceleration.Register.support V ⊆ Z₀.zone,
      Same η (erased η hη.le hu (unmarkedGraph Z₀ b₀ z P hη hb ∅ t (Acceleration.Register.support V)))
        (includeCell F r le_rfl hX (product g η hV x₀)))
    (hs : Symmetric η (project g η Z₀.zone sample₀))
    (he : ∀ y, continuation R b y t = α * ↑(N.eval _ y observation₀)) :
    Z₀.partition t = α * Translation.Reversal.Normalize.total Z₀.zone G t ∧
    1 = α * Translation.Reversal.Normalize.total Z₀.zone G₀ t := by
  exact ⟨hsig.partition.trans (total_read Z₀ b₀ z P R d hη hb g hu o curve x ht hz hc
      Subset.rfl G hG hp hs (fun _ _ _ => he _)),
    hsig.free.symm.trans (total_read Z₀ b₀ z P R d hη hb g hu o curve x₀ ht hz hc
      (empty_subset _) G₀ hF hf hs (fun _ _ _ => he _))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
