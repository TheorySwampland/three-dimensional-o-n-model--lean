module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Proxy.Component

/-! Split a finite support into its marked cluster and the unique remaining allowed packet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Proxy.Seed

open Reference Finset Filter Metric
open Acceleration.Register
open Translation.Packet (packets mem_packets grid seedRegister remaining outside)
open Translation.Attach (starts)
open Shield.Final.Fair (SlotIndex degree append payment)
open Shield.Final.Direct (Prefix Route)
open scoped Classical Topology

variable {A : Type} [MeasurableSpace A] {Z : Tilt A}
    {m N : ℕ} {H s : ℝ} {hH : 0 ≤ H}
    {U : ℕ → Finset Site} {X M W : Finset Site} {T : Finset (Finset Site)}

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

open Joining.Precision.Partition (exists_component)

theorem decompose (m : ℕ) (hH : 0 ≤ H) (M : Finset Site) (hx : X ⊆ Z.zone) :
    ∃ W ∈ starts (grid Z.zone hH) (seedRegister m M) Z.zone,
      ∃ T ∈ packets H (outside H Z.zone (M ∪ W)),
        X = W ∪ support T ∧ X.card = W.card + size T := by
  obtain ⟨W,hw,ha,hf⟩ := exists_component
    ((grid Z.zone hH).neighbors Z.zone (fun i => {i}))
    ((grid Z.zone hH).hits Z.zone (fun i => {i}) ((seedRegister m M).current 0)) hx
  have hW : W ∈ starts (grid Z.zone hH) (seedRegister m M) Z.zone :=
    mem_filter.mpr ⟨mem_powerset.mpr (hw.trans hx),ha⟩
  have h₁ : X \ W ⊆ Attach.remote Z (grid Z.zone hH) M W := by
    have hd : (inferInstance : DecidableEq Site) = (fun a b => Classical.propDecidable (a = b)) :=
      Subsingleton.elim _ _
    rw [Packet.seed_current,← hd] at hf
    exact hf
  have hs : split H (X \ W) ⊆ outside H Z.zone (M ∪ W) :=
    Shield.Final.kept hH (sdiff_subset.trans hx)
      ((apart_iff hH).mpr fun _ hi => ((Packet.remote_iff hH).mp (h₁ hi)).2)
  have ht := mem_packets.mpr ⟨hs,split_packet hH _⟩
  refine ⟨W,hW,_,ht,?_,?_⟩
  · rw [support_split,union_sdiff_of_subset hw]
  rw [← Shield.Final.first (m := m) Z hH M W] at ht
  have he := (History.seed hW ht).2
  rwa [support_split,union_sdiff_of_subset hw] at he

theorem initial {W : Finset Site}
    (ht : T ∈ packets H (outside H (U 1) (M ∪ W))) :
    Prefix m H U N (M ∪ W) (append ∅ 0 T) ∧ degree (append ∅ 0 T) = size T := by
  have hr : Route m H U (M ∪ W) 0 (M ∪ W) ∅ := .start
  exact ⟨hr.finish (Nat.zero_le _) ht,by rw [hr.valid.degree_append]; simp [degree]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Proxy.Seed
end
