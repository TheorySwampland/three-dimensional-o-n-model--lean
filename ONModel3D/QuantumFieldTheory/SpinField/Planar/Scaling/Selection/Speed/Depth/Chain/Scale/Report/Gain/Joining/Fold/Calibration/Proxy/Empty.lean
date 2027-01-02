module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Proxy.Selected

/-! Recover the exact empty-support value from the recorded initial row. -/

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

theorem initial_membership (m : ℕ) (hH : 0 ≤ H) (M : Finset Site) (hx : X ⊆ Z.zone) :
    cluster m Z hH M X ∈ starts (grid Z.zone hH) (seedRegister m M) Z.zone ∧
    residual m Z hH M X ∈ packets H (outside H Z.zone (M ∪ cluster m Z hH M X)) := by
  obtain ⟨W,hw,T,ht,rfl,_⟩ := decompose m hH M hx
  obtain ⟨hc,hr⟩ := recover hw ht
  rw [hc,hr]
  exact ⟨hw,ht⟩

include h in
theorem Selected.initial_empty (hu : U 1 = Z.zone) :
    ∅ ∈ starts (grid Z.zone hH) (seedRegister m M) Z.zone ∧
    ∅ ∈ packets H (outside H Z.zone M) ∧
    ∀ᶠ t : ℝ in l, marked m Z hH M l s y t ∅ = y ∅ t ∅ := by
  have hx : (∅ : Finset Site) ⊆ Z.zone := empty_subset _
  have hv := h.initial_value hu hx
  have hm := initial_membership m hH M hx
  have hc : cluster m Z hH M ∅ = ∅ := by simp [cluster]
  have hr : residual m Z hH M ∅ = ∅ := by simp [residual,hc,split_empty hH]
  rw [hc,hr,union_empty] at hm
  refine ⟨hm.1,hm.2,?_⟩
  filter_upwards [hv] with t ht
  simpa [hc,hr,append] using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Proxy.Seed
end
