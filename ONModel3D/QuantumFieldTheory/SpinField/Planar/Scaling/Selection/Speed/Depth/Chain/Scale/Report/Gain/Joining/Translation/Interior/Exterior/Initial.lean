module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Charge the initial enclosing sphere exactly once. An arbitrary fixed collection of input cells incurs finite overhead and the same width as the original graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior

open Finset Network Network.Flow Network.Flow.Room
open Network.Volume (unitVolume)
open Acceleration.Support (Carrier Fiber omega_cover)
open Stress.Fixed.Construction.Mesh.Root (embed)
open QFTInfra.Foundation (Point radius)
open Real (exp log)
open Acceleration.Start (cost_nonneg)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {q : Flow.Sphere} {w : Flow.Family}
    {r u : ℝ} {X : Finset Site} {η a : Wide}

set_option maxHeartbeats 950000

def entryCharge (G : Frame κ) (X : Finset Site) (q : Flow.Sphere) :=
  1 + gapRate G.ratio.val * (X.card * (8*unitVolume) * log (q.2.val/2))

def paddedPrice (G : Frame κ) (η : Wide) (w : Flow.Family) (q : Flow.Sphere) :=
  Slot.price G 0 w * exp (η.val * expense G.ratio.val (pad w q).2)

theorem padded_pos (G : Frame κ) (η : Wide) (w : Flow.Family) (q : Flow.Sphere) :
    0 < paddedPrice G η w q := mul_pos (Slot.price_pos ..) (Real.exp_pos _)

theorem initial_size (hf : 2 ≤ F.protect) (h : Enclosure F w q)
    (hp : 1 ≤ G.protect) (hu : u ≤ 1) (hw : Carrier G u r X w) (hq : 2 ≤ q.2.val)
    (hr : G.ratio.val = F.ratio.val) :
    expense G.ratio.val (pad w q).2 ≤ Slot.size G w + entryCharge G X q := by
  have h₁ := sparse_gap hf h hp hu hw hq
  rw [← hr] at h₁
  have hc : Fintype.card (Fin (pad w q).1) = w.1+1 := by rw [Fintype.card_fin,pad_size]
  rw [expense,hc,count_pad,Slot.size,entryCharge,Nat.cast_add,Nat.cast_one]
  linarith only [mul_le_mul_of_nonneg_left h₁ (gapRate_pos G.ratio.val).le]

theorem initial_price (hf : 2 ≤ F.protect) (h : Enclosure F w q)
    (hp : 1 ≤ G.protect) (hu : u ≤ 1) (hw : Carrier G u r X w) (hq : 2 ≤ q.2.val)
    (hr : G.ratio.val = F.ratio.val) (hη : η.val ≤ a.val) :
    paddedPrice G η w q ≤ exp (η.val * entryCharge G X q) * Slot.price G a.val w := by
  have ht : η.val * expense G.ratio.val (pad w q).2 ≤
      a.val * Slot.size G w + η.val * entryCharge G X q := by
    refine (mul_le_mul_of_nonneg_left (initial_size hf h hp hu hw hq hr) η.nonneg).trans ?_
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hη (cost_nonneg _ _)) le_rfl
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht) (Slot.price_pos G 0 w).le).trans_eq ?_
  rw [Real.exp_add,Slot.price,Slot.price,zero_mul,Real.exp_zero]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior
end
