module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Order.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Stipend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Quarter
import Mathlib.Tactic.NormNum
/-! Apply the real degree estimate to a single supported activity. No analyticity of the eventual marking test is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Order

open Finset
open scoped Classical

open Filter Metric Network Network.Flow
open Acceleration.Bundle (Activity view)
open Acceleration.Scalar (Hull embed)
open Translation.Reversal (slot slot_regular slot_real slot_payment feeAt curveAt curve_real
  curve_regular curve_bound)
open scoped Topology

variable {ι : Type} {Φ : Frame ι} {u r A s L : ℝ} {X : Finset Site} {j : ℕ}
    {p : ℂ → Hull (Activity Φ u r)} {q : ℝ → Activity Φ u r} {t : ℂ}

theorem slot_price (hA : 0 < A) (hs : 0 < s) (hL : 0 < L)
    (hx : X.Nonempty) (ho : AtLeast X.card (fun z => view Φ u r A X (q z)))
    (ha : ∀ z ∈ closedBall (0:ℂ) s, AnalyticAt ℂ p z)
    (hr : ∀ᶠ z : ℝ in 𝓝 0, p z = embed _ (q z))
    (hb : ∀ z : ℂ, ‖z‖ = s → ‖p z‖ ≤ L*s*(1/4)^j) (ht : ‖t‖ ≤ s) :
    2*‖slot Φ u r A X (p t)‖ ≤
      ‖Translation.Packet.weight (feeAt (8*L) (A⁻¹/s) (j+1)) t X‖ := by
  obtain ⟨C,_,hc⟩ := ho
  rw [Translation.Packet.weight,norm_mul,norm_pow,mul_comm _ (‖t‖^X.card),mul_comm (2:ℝ),← le_div_iff₀
    (by norm_num : (0:ℝ) < 2),mul_div_assoc]
  refine disk (C := C) hs ht (fun z hz => slot_regular (ha z hz)) ?_ ?_
  · filter_upwards [hr.filter_mono nhdsWithin_le_nhds,hc.filter_mono nhdsWithin_le_nhds]
      with z h₁ h₂
    rw [h₁,slot_real,Acceleration.Scalar.embed_norm]
    exact h₂
  intro z hz
  have he := slot_payment hA hs hL hz hx (hb z hz)
  rw [Translation.Packet.weight,norm_mul,norm_pow,hz,mul_comm (2:ℝ),mul_comm _ (s^X.card),
    ← le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_div_assoc] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Order
end
