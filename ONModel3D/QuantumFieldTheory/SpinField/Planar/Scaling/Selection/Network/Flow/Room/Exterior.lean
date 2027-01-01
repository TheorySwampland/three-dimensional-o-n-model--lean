module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Expense
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform transfer prices for a growing exterior chain, with the hull retained in the source when integrating the new point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room

open Real (exp log)
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Volume (unitVolume unitVolume_pos)
open Filter
open scoped Classical

variable {A B C D E K L M R r d a c ε : ℝ} {k l m n i j : ℕ} {q s : Sphere}
    {u v w : Family}
variable {κ : Type} {F : Frame κ} {b : Fin F.ends.count} {z : Fin w.1}
variable {N : Tuning κ}
open scoped Topology

def UnitCharge (F : Frame κ) (K c : ℝ) (w : Family) : Prop :=
  |c| * F.diagram.amp w * exp (max 0 (F.diagram.size w - 0)) ≤ K * 1

theorem unit_charge (h : Bill.Paid F.ratio.val F.cost K c (bill F.ratio.val w) emptyBill) :
    UnitCharge F K c w := by
  have he : emptyBill.amp F.ratio.val F.cost = 1 := by simp [emptyBill,Bill.amp]
  rw [Bill.Paid,he] at h
  exact h

theorem sixteen (hf : Fit F) : 16 ≤ F.ratio.val := by
  nlinarith only [hf.protect,hf.ratio]

namespace Ample

variable (h : Ample F N K) (hf : Fit F)
include h hf

theorem wrap_price (w : Family) (q : Sphere) (n : ℕ) :
    Charge F K (F.puff n) (pad (Frame.wrap ((w,q),n)) q) (pad w q) := by
  have hl := line_out F.ratio_ge q n
  have hm := hl.outward_pad w q rfl le_rfl hl.le
  exact charge ((hm.external (sixteen hf) F.cost_pos).mono
    F.ratio.property F.cost_pos h.bounds.wrap)

theorem shells_price (q : Sphere) (n : ℕ) :
    UnitCharge F K (F.puff n) (pad (ring q n) q) := by
  have hl := line_out F.ratio_ge q n
  have hm := hl.outward_pad vacant q rfl le_rfl hl.le
  have he : bill F.ratio.val (join vacant (pad (ring q n) q)) =
      bill F.ratio.val (pad (join vacant (ring q n)) q) :=
    reassociate _ _ _ (seed q)
  rw [← he] at hm
  exact unit_charge (((vacuum hm).external (sixteen hf) F.cost_pos).mono
    F.ratio.property F.cost_pos h.bounds.shells)

theorem crown_price (w : Family) (q : Sphere) (b : Fin F.ends.count) (n : ℕ) :
    Charge F K (F.puff n) (join w (F.crown b ((w,q),n))) (pad w q) := by
  have hm := (fits_outer hf b).crown hf (outer_size F b) w q n
  exact charge ((hm.external (sixteen hf) F.cost_pos).mono
    F.ratio.property F.cost_pos h.bounds.crown)

theorem vacant_price (w : Family) (q : Sphere) (b : Fin F.ends.count) (n : ℕ) :
    UnitCharge F K (F.puff n) (F.crown b ((w,q),n)) := by
  have hm := (fits_outer hf b).crown hf (outer_size F b) vacant q n
  exact unit_charge (((vacuum hm).external (sixteen hf) F.cost_pos).mono
    F.ratio.property F.cost_pos h.bounds.vacant)

end Ample

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
