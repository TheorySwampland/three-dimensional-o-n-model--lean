module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Proxy.Selected

/-! Compare an exterior table with any cylinder expression by checking the real value of each admissible initial packet. -/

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

variable {J : Finset Site → Finset SlotIndex → ℂ → ℂ}
    {y : Finset Site → ℝ → Finset SlotIndex → ℂ} {l : Filter ℝ}

def Samples (m : ℕ) (Z : Tilt A) (hH : 0 ≤ H) (M : Finset Site)
    (y : Finset Site → ℝ → Finset SlotIndex → ℂ) (X : Finset Site) (l : Filter ℝ) (f : ℂ → ℂ) :=
  ∀ W ∈ starts (grid Z.zone hH) (seedRegister m M) Z.zone,
  ∀ T ∈ packets H (outside H Z.zone (M ∪ W)), X = W ∪ Acceleration.Register.support T →
    ∀ᶠ t : ℝ in l, (t:ℂ)^W.card * y W t (append ∅ 0 T) = f t

theorem Selected.axis {f : ℂ → ℂ} (h : Selected m U N Z hH M l s y)
    (hu : U 1 = Z.zone) (hx : X ⊆ Z.zone) (he : Samples m Z hH M y X l f) :
    ∀ᶠ t : ℝ in l, marked m Z hH M l s y t X = f t := by
  obtain ⟨W,hw,T,ht,rfl,_⟩ := decompose m hH M hx
  filter_upwards [real_value (N := N) (J := rows l s y) (y := y) hu
    (fun W hw V hv => (h W hw V hv).2.1) hw ht, he W hw T ht rfl] with t hh ht
  exact hh.trans ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Proxy.Seed
end
