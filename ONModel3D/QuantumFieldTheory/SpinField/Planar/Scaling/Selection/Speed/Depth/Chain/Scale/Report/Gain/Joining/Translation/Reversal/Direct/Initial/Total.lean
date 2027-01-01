module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Initial.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Decompose

/-! Sum all occupied supports against the same physical normalization, including the empty support. -/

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

open Translation.Reversal (evaluate split_packet support_split)

include d ht hz hc in
theorem total_read (hU : U ⊆ Z₀.zone) (G : ℂ → Finset Site → ℂ)
    (hG : ∀ V, ∀ hV : Packet H V, Acceleration.Register.support V ⊆ Z₀.zone →
      G t (Acceleration.Register.support V) = ↑(read g η hV sample₀ x))
    (hp : ∀ V, ∀ hV : Packet H V, ∀ hX : Acceleration.Register.support V ⊆ Z₀.zone,
      Same η (erased η hη.le hu (graph₀ (Acceleration.Register.support V)))
        (includeCell F r le_rfl hX (product g η hV x)))
    (hs : Symmetric η (project g η Z₀.zone sample₀))
    (he : ∀ X ⊆ Z₀.zone, ∀ j,
      let y := N.reindex forget measurable_forget (row Z₀ b₀ z P hη hb U t X j)
      continuation R b y t = α * ↑(N.eval _ y observation₀)) :
    Translation.Reversal.evaluate (t:ℂ) trial₀ Z₀.zone = α * Translation.Reversal.Normalize.total Z₀.zone G t := by
  rw [Translation.Reversal.evaluate,Translation.Reversal.Normalize.total,mul_sum]
  refine sum_congr rfl (fun X hX => ?_)
  have hx := mem_powerset.mp hX
  have hh := split_packet g.geometry.positive.le X
  have hv := (support_split H X).le.trans hx
  have hm := packet_read Z₀ b₀ z P R d hη hb g hu o curve x ht hz hc hU hh hv
    (hp _ hh hv) hs (he _ hv)
  rw [← hG _ hh hv,support_split] at hm
  exact hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
