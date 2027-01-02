module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Join.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Pulse.Channel

/-! Identify the true terminal readings at the empty and singly occupied labels. Both use the same measured pin family, on exactly the support reachable from the vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Pulse

open Network Network.Flow Finset MeasureTheory Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space unit Carrier)
open Translation.Reversal.Monomial (Responses stamped place unassigned)
open Route (Body)
open Route.Trace.Component.Splice (MeasuredPins)
open scoped Classical Topology

variable {κ Z : Type} [Fintype Z] {G : Frame κ} {u v r B K : ℝ}
    {X V : Finset Site} {η θ χ β : Wide}
    (D : Body (↥V) Z G u r X η θ B K)
    (f : Table.Map (Label.State (↥V) Z G u r X))
    {H : Responses G u r X V Z} (p : ↥V → Z)
    (hf : ∀ w, Slot.price G η.val w.2.val * f w = stamped p H w)
    (z : Z) {U : ∀ i : ↥V, Space G v r {i.val}} {T₀ : Table.Map (Fiber G u r X)}
    (hm : MeasuredPins β χ p H U T₀)
set_option maxHeartbeats 850000

include hf hm in
theorem current_empty (hβ : η.val ≤ β.val) (i : Site) (hi : i ∈ X) (hv : i ∉ V)
    (w : Fiber G u r X) (hw : Carrier G u r {i} w.val) :
    current D f β (Label.start z) (i,w) =
      Route.Trace.Component.Splice.fixed (Route.Trace.Component.Splice.collect β χ U (univ : Finset ↥V).toList T₀) (i,w) := by
  rw [current,N.pre_apply,Route.Trace.Component.Splice.fixed_apply]
  apply mul_left_cancel₀ (Slot.price_pos G β.val w.val).ne'
  have hd : Disjoint (unassigned V ∅) {i} :=
    disjoint_singleton_right.mpr (fun h => hv (mem_sdiff.mp h).1)
  have he := hm.value ∅ (univ : Finset ↥V).toList (Finset.nodup_toList _) (by simp) {i} hd
    (singleton_subset_iff.mpr hi) w hw
  rw [printed_at D f p hf hβ,he,stamped,ite_eq_left (by simp [Label.start])]
  rfl

include hf hm in
theorem current_first (hβ : η.val ≤ β.val) (i : ↥V) (hi : i.val ∈ X)
    (w : Fiber G u r X) (hw : Carrier G u r {i.val} w.val) :
    current D f β ((Label.start z).add i (p i)) (i.val,w) =
      Route.Trace.Component.Splice.fixed (Route.Trace.Component.Splice.collect β χ U ((univ : Finset ↥V).toList.erase i) T₀) (i.val,w) := by
  rw [current,N.pre_apply,Route.Trace.Component.Splice.fixed_apply]
  apply mul_left_cancel₀ (Slot.price_pos G β.val w.val).ne'
  have hn := Finset.nodup_toList (univ : Finset ↥V)
  have hd : Disjoint (unassigned V {i}) {i.val} := by
    apply disjoint_singleton_right.mpr
    exact fun h => (mem_sdiff.mp h).2 (mem_image.mpr ⟨i,mem_singleton_self _,rfl⟩)
  rw [matched D f p hf z hβ]
  exact (hm.value {i} ((univ : Finset ↥V).toList.erase i) (hn.erase i)
    (fun j => by rw [hn.mem_erase_iff]; simp) {i.val} hd
    (singleton_subset_iff.mpr hi) w hw).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Pulse
end
