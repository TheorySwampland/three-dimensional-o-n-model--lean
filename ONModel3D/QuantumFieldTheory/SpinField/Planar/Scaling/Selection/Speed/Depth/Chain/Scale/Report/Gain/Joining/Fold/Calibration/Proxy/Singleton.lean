module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Proxy.Empty

/-! Classify the first marked contribution by attachment to the prescribed pins. -/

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

variable {y : Finset Site → ℝ → Finset SlotIndex → ℂ} {l : Filter ℝ}
    (h : Selected m U N Z hH M l s y)

theorem split_one (hH : 0 ≤ H) (hc : X.card = 1) : split H X = {X} := by
  obtain ⟨x,rfl⟩ := card_eq_one.mp hc
  have hp : Acceleration.Register.Packet H {{x}} := by
    constructor
    · intro Y hY
      rw [mem_singleton.mp hY]
      exact singleton_connected hH x
    intro Y hY Z hZ hn
    exact (hn ((mem_singleton.mp hY).trans (mem_singleton.mp hZ).symm)).elim
  have hs : Acceleration.Register.support {{x}} = {x} := by
    ext i
    simp only [mem_support,mem_singleton,exists_eq_left]
  have he := split_support hp
  rwa [hs] at he

include h in
theorem Selected.initial_singleton (hu : U 1 = Z.zone) (hx : X ⊆ Z.zone) (hc : X.card = 1) :
    (cluster m Z hH M X = X ∧
      X ∈ starts (grid Z.zone hH) (seedRegister m M) Z.zone ∧
      ∅ ∈ packets H (outside H Z.zone (M ∪ X)) ∧
      ∀ᶠ t : ℝ in l, marked m Z hH M l s y t X = (t : ℂ) * y X t ∅) ∨
    (cluster m Z hH M X = ∅ ∧ Disjoint M X ∧
      ∅ ∈ starts (grid Z.zone hH) (seedRegister m M) Z.zone ∧
      {X} ∈ packets H (outside H Z.zone M) ∧
      ∀ᶠ t : ℝ in l, marked m Z hH M l s y t X = y ∅ t (append ∅ 0 {X})) := by
  have hm := initial_membership m hH M hx
  have hv := h.initial_value hu hx
  by_cases he : cluster m Z hH M X = ∅
  · have hr : residual m Z hH M X = {X} := by
      rw [residual,he,sdiff_empty,split_one hH hc]
    rw [he,hr,union_empty] at hm
    have ha : (lattice H).Apart X M :=
      (mem_filter.mp ((mem_packets.mp hm.2).1 (mem_singleton_self X))).2
    refine .inr ⟨he,ha.disjoint.symm,hm.1,hm.2,?_⟩
    filter_upwards [hv] with t ht
    simpa [he,hr] using ht
  have hf : cluster m Z hH M X = X :=
    eq_of_subset_of_card_le (filter_subset _ _) (hc.trans_le (card_pos.mpr (ne_empty_iff_nonempty.mp he)))
  have hr : residual m Z hH M X = ∅ := by
    rw [residual,hf,sdiff_self]
    exact split_empty hH
  rw [hf,hr] at hm
  refine .inl ⟨hf,hm.1,hm.2,?_⟩
  filter_upwards [hv] with t ht
  simpa [hf,hr,hc,append] using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Proxy.Seed
end
