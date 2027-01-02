module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Terminal.Aperture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Terminal.Span
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Keep the price of an additional occupied slot independent of the number of marked probes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct

open Finset
open Spherical.Atlas.Gap.Branch (Window)
open Stress.Fixed.Construction.Mesh.Root.Block (width index)
open scoped Classical

variable {m j N : ℕ} {H r u δ K : ℝ} {S W X Y M : Finset Site}
    {w : Window m}

set_option maxHeartbeats 1100000

open Fair (SlotIndex degree volume)
open Frozen.Native (slots level)
open Frozen.Native.Anchor (focus Fits)
open Spherical.Atlas.Gap (outerCost outerCost_pos)
open Spherical.Atlas (Space)
open StatisticalMechanics (move)
open Network.Flow (Frame)
open Network.Flow.Slot (scale)
open Acceleration.Cluster (Scheme)
open Translation.Attach (starts)
open Translation.Packet (grid seedRegister)
open Translation.Reversal.Direct (domain)
open Real (log)

variable {κ : Type} {F : Frame κ} {L : Finset SlotIndex}
    {B D : ℝ} {v : Site} {l n p : ℕ} {E : Finset Site}

def pinFee (F : Frame κ) (m l p : ℕ) (H r u B : ℝ) :=
  ((p:ℝ)+1) * (outerCost * (5*log 2)) + outerCost * (fixedCost F m l H r u B + log 2)

def levelFee (m : ℕ) := outerCost * (1+log (width m))

theorem pin_fee {l : ℕ} (hp : E.card ≤ p+1) (hs : E ⊆ StatisticalMechanics.move v (Translation.window n))
    (h : max 0 (log (D/w.pitch 0)) ≤ spanCost F m l n H r u B W L) :
    (startCloud w E).cost D ≤ pinFee F m l p H r u B*(n+1) +
      levelFee m * ((W.card:ℝ)+volume L) := by
  have hc : (E.card:ℝ) ≤ p+1 := by exact_mod_cast hp
  have h₁ : (E.card:ℝ)*((n:ℝ)+5) ≤ ((p:ℝ)+1)*5*((n:ℝ)+1) := by
    rw [mul_assoc]
    exact mul_le_mul hc (by linarith only [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
      (by positivity)
  have h₂ := mul_le_mul_of_nonneg_right h₁
    (mul_nonneg outerCost_pos.le (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)))
  have h₃ := mul_nonneg (show 0 ≤ fixedCost F m l H r u B from le_max_left ..)
    (Nat.cast_nonneg (α := ℝ) n)
  have h₄ := mul_nonneg outerCost_pos.le h₃
  have h₅ := mul_nonneg outerCost_pos.le (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  refine (start_span w hs D).trans
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left h outerCost_pos.le)).trans ?_)
  unfold spanCost pinFee levelFee
  linarith only [h₂,h₄,h₅]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct
end
