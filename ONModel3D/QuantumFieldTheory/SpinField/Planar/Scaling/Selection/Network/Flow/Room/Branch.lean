module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Mark
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Walls placed on either side of a cut add no active grid points. On the side containing the new point the next insertion remains admissible. -/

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

variable {S : Finset Volume.Space}

theorem trace_closed (F : Frame κ) (S : Finset Volume.Space) (w : Family) (q : Sphere)
    (i : Fin F.ends.count) (k : Bool) :
    trace F.protect F.ratio.val q S (F.closed i k (tag (w,q))) ⊆
      trace F.protect F.ratio.val q S (F.dropped (tag (w,q))).1 := by
  cases k <;>
    simp only [Frame.closed,Frame.dropped,unmark,trace_join,
      trace_plain _ _ _ _ (Pattern.plain _ _ _),Finset.union_empty]
  · exact Finset.subset_union_right
  exact Finset.subset_union_left

namespace Cut

variable (h : Cut F.protect F.ratio.val w (F.gate (tag (w,q))) n z)
    (hf : Fit F) (hb : Buffered F.protect F.ratio.val q w)
    (hm : MeetsBand F.protect F.ratio.val n (F.gate (tag (w,q))) q)

include h hf

theorem proper_closed (hp : Slot.Placement F (1/3)) (hw : F.Tuned w)
    (i : Fin F.ends.count) (k : Bool) : Proper F (F.closed i k (tag (w,q))) := by
  cases k
  · exact h.proper_right hw hf hp i
  exact h.proper_left hw hf hp i

include hb hm

theorem buffered_closed (i : Fin F.ends.count) (k : Bool)
    (hi : tag (w,q) ∈ (cond k F.interior F.interiorᶜ)) :
    Buffered F.protect F.ratio.val q (F.closed i k (tag (w,q))) := by
  cases k
  · exact hb.close_right h hf hm (le_of_not_gt hi) i
  exact hb.close_left h hf hm hi i

theorem split_price (ha : Ample F N K) (i j : Fin F.ends.count) (k : Bool)
    (hi : tag (w,q) ∈ (cond k F.interior F.interiorᶜ)) :
    PairCharge F K (-1) (pad (F.closed i k (tag (w,q))) q) (F.closed j (!k) (tag (w,q)))
      (pad w q) := by
  have hu : |(-1:ℝ)| ≤ 1 := by norm_num
  cases k
  · have ho : (F.gate (tag (w,q))).2.val ≤ radius (q.1-(F.gate (tag (w,q))).1) := le_of_not_gt hi
    have hd := h.price_right hf (fits_inner hf i) (fits_outer hf j)
      (inner_size F i) (outer_size F j) ho
    exact pairCharge ((hd.fixed F.ratio_ge F.cost_pos hu).mono
      F.ratio.property F.cost_pos ha.bounds.divide)
  have hg : q.2.val ≤ (F.gate (tag (w,q))).2.val := by
    exact (le_mul_of_one_le_left q.2.property.le (by norm_num : (1:ℝ) ≤ 8)).trans (hb.gate h hm)
  have hd := h.price_left hf (fits_outer hf i) (fits_inner hf j)
    (outer_size F i) (inner_size F j) hi hg
  exact pairCharge ((hd.fixed F.ratio_ge F.cost_pos hu).mono
    F.ratio.property F.cost_pos ha.bounds.divide)

end Cut

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
