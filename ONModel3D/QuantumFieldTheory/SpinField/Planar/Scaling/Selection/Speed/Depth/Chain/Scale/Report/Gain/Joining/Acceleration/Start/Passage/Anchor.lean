module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage.Bill
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Halo
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At a clearance point the closest old item is an anchor at the correct scale. No diameter comparison is needed when the cutoff is fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage

open Network Network.Flow Network.Flow.Room
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Current.Multiple (norm_le_radius)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Carrier)
open Network.Volume (unitVolume unitVolume_pos)
open scoped Classical

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {w u v : Flow.Family}
    {s q : Flow.Sphere} {a : Fin w.1} {x : Site} {X : Finset Site}
    {b r d D K : ℝ} {n k : ℕ} {i j : Item}

open Start.Contact (fixed)
open Real (log)
variable {y : Point 2}

def anchorFee (F : Frame κ) (T : Tuning κ) :=
  1 + gapRate F.ratio.val * (unitVolume * (log (reduction F T)+3))

def anchorCost (F : Frame κ) (T : Tuning κ) := Start.Contact.cost F 1 (anchorFee F T)

theorem anchorCost_pos (F : Frame κ) (T : Tuning κ) : 0 < anchorCost F T :=
  Start.Contact.cost_pos _ _ _

theorem anchor_gap (F : Frame κ) (T : Tuning κ) (hw : w.1 ≠ 0)
    (hy : clearance w y ≤ 2) :
    gaps (pad w (F.around T.fine w y)).2 2 ≤ gaps w.2 2 +
      unitVolume * (log (reduction F T)+3) := by
  let q := F.around T.fine w y
  obtain ⟨i,hi⟩ := nearest hw y
  have h₁ (j : Fin (seed q).1) : radius (((seed q).2 j).center-(w.2 i).center) ≤ clearance w y :=
    (le_max_left _ _).trans_eq hi.symm
  have h₂ : (w.2 i).first ≤ clearance w y := (le_max_right _ _).trans_eq hi.symm
  have h₃ : q.2.val ≤ clearance w y := (le_mul_of_one_le_left q.2.property.le
    (one_le_pow₀ F.period_gt.le)).trans (around_le F T.fine hw y)
  have h₄ := append_gap i h₁ h₂ q.2.property (fun _ => le_rfl) h₃ hy
  have h₅ := Real.log_le_log (div_pos (clearance_pos hw y) q.2.property)
    ((div_le_iff₀ q.2.property).mpr (clearance_lt F T hw y).le)
  rw [show (seed q).1 = 1 from rfl,Nat.cast_one,one_mul] at h₄
  exact h₄.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add h₅ le_rfl)
    unitVolume_pos.le))

theorem anchor_loss (F : Frame κ) (T : Tuning κ) (hw : w.1 ≠ 0)
    (hy : clearance w y ≤ 2) :
    Bill.Loss 1 0 (anchorFee F T) (fixed F (pad w (F.around T.fine w y))) (fixed F w) := by
  let q := F.around T.fine w y
  refine ⟨le_rfl,show w.1 ≤ w.1+1+1 by omega,?_,?_⟩
  · change count w.2 + 0 ≤ count (pad w q).2 + 1
    rw [count_pad]
    exact Nat.le_succ _
  change Slot.size F (pad w (F.around T.fine w y)) ≤ Slot.size F w + anchorFee F T
  rw [Slot.size,Slot.size,count_pad,anchorFee,show ((pad w (F.around T.fine w y)).1:ℝ) = ((w.1 + 1:ℕ):ℝ) from rfl,Nat.cast_add,Nat.cast_one]
  linarith only [mul_le_mul_of_nonneg_left (anchor_gap F T hw hy) (gapRate_pos F.ratio.val).le]

theorem anchor_price (F : Frame κ) (T : Tuning κ) (hw : w.1 ≠ 0)
    (hy : clearance w y ≤ 2) (η : Wide) :
    Slot.price F η.val (pad w (F.around T.fine w y)) ≤ anchorCost F T * Slot.price F η.val w := by
  have hh := Start.Contact.compare ((anchor_loss F T hw hy).fixed F.ratio_ge F.cost_pos
    (show |(1:ℝ)| ≤ 1 by norm_num)) η
  simpa only [abs_one,one_mul,Bill.limit,anchorCost,Start.Contact.cost] using hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage
end
