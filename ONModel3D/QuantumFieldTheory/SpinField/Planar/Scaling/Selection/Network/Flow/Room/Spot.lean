module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Clearance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Expense
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Charge a point at the clearance scale to the diagram, retaining a boundary or paying for its cap first. -/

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
variable {x y : Point 2}

theorem spot_loss_of_below (F : Frame κ) (N : Tuning κ) (hw : w.1 ≠ 0)
    (hd : clearance w y ≤ extent F N*breadth F.ratio.val v.2)
    (hv : ∀ i, ∃ j, v.2 j = w.2 i) :
    Bill.Loss 1 0 (fee F.ratio.val 1 (extent F N) (reduction F N))
      (bill F.ratio.val (pad v (F.around N.fine w y))) (bill F.ratio.val v) := by
  let q := F.around N.fine w y
  obtain ⟨i,hi⟩ := nearest hw y
  obtain ⟨j,hj⟩ := hv i
  have hr : q.2.val ≤ clearance w y :=
    (le_mul_of_one_le_left q.2.property.le (one_le_pow₀ F.period_gt.le)).trans
      (around_le F N.fine hw y)
  refine grow_local (v := seed q) F.ratio_ge j ?_ ?_ q.2.property
    (fun _ => le_rfl) (fun _ => hr) hr hd le_rfl
    ((div_le_iff₀ q.2.property).mpr (clearance_lt F N hw y).le) (count_seed q)
  · intro l
    rw [hj,hi]
    exact le_max_left _ _
  rw [hj,hi]
  exact le_max_right _ _

theorem spot_loss (F : Frame κ) (N : Tuning κ) (hw : w.1 ≠ 0)
    (hd : clearance w y ≤ extent F N*breadth F.ratio.val (pad w s).2) :
    Bill.Loss 2 0 (spotFee F N)
      (bill F.ratio.val (pad w (F.around N.fine w y))) (bill F.ratio.val (pad w s)) := by
  have hh := spot_loss_of_below F N hw hd (fun i =>
    ⟨Fin.castAdd 1 i,by simp only [pad,join,Fin.append_left]⟩)
  rw [show bill F.ratio.val (pad (pad w s) (F.around N.fine w y)) =
      bill F.ratio.val (pad (pad w (F.around N.fine w y)) s) from
      move_pad F.ratio.val w (seed s) (F.around N.fine w y)] at hh
  exact (pad_loss _ s _).trans hh

namespace Ample

variable (h : Ample F N K)
include h

theorem spot (hw : w.1 ≠ 0) (hd : clearance w y ≤ extent F N*breadth F.ratio.val w.2) :
    Charge F K 1 (pad w (F.around N.fine w y)) w := by
  have hl := spot_loss_of_below F N hw hd (fun i => ⟨i,rfl⟩)
  have hm := hl.mono (show 1 ≤ 2 by decide) le_rfl
    (show fee F.ratio.val 1 (extent F N) (reduction F N) ≤ spotFee F N from
      le_add_of_nonneg_left zero_le_one)
  exact charge ((hm.fixed F.ratio_ge F.cost_pos (show |(1:ℝ)| ≤ 1 by norm_num)).mono
    F.ratio.property F.cost_pos h.bounds.spot)

theorem spot_pad (hw : w.1 ≠ 0) (hd : clearance w y ≤ extent F N*breadth F.ratio.val (pad w s).2) :
    Charge F K 1 (pad w (F.around N.fine w y)) (pad w s) :=
  charge (((spot_loss F N hw hd).fixed F.ratio_ge F.cost_pos (show |(1:ℝ)| ≤ 1 by norm_num)).mono
    F.ratio.property F.cost_pos h.bounds.spot)

theorem spot_cap (hc : Cluster F.ratio.val (capSize F) 4 F.ends.unit.val s v)
    (hw : (join w v).1 ≠ 0)
    (hd : clearance (join w v) y ≤ extent F N*breadth F.ratio.val (pad (join w v) s).2) :
    Charge F K 1 (pad (join w v) (F.around N.fine (join w v) y)) (pad w s) := by
  have hl := spot_loss F N hw hd
  rw [move_pad F.ratio.val w v s] at hl
  exact charge (((hl.trans (hc.loss F.ratio_ge w)).fixed F.ratio_ge F.cost_pos
    (show |(1:ℝ)| ≤ 1 by norm_num)).mono F.ratio.property F.cost_pos h.bounds.capSpot)

end Ample

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
