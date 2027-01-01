module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Expense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Mark
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The insertion in a cleared sphere consists of a small local word with an enclosing chain. Both evaluations have uniform cost. -/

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

open Letter.Period.Magnetic

theorem Ample.terminal (h : Ample F N K) (hf : Fit F) (hp : Slot.Placement F (1/3))
    (hc : ClearAt F w q) : Terminal F K (w,q) := by
  have hu : (1:ℝ)/3 < 1/2 := by norm_num
  have ha (i : Fin F.ends.count) (n : ℕ) :=
    Slot.valid_arm hf hu (hp.localWord i) le_rfl n
  obtain ⟨p,hq⟩ := hc.power
  have hl (i : Fin F.ends.count) (n : ℕ) : Proper F (F.limb i (tag (w,q),n)) := by
    change Proper F (Flow.arm F.ratio F.ends.unit (F.ends.inner i) q n)
    rw [← place_arm]
    exact ⟨Placement.legal_place _ _ (ha i n).1,Placement.tuned_place _ _ hq (ha i n).2.1⟩
  refine ⟨hc,hl,fun i n => ⟨?_,Slot.tuned_join F hc.tuned (hl i n).tuned⟩,?_,?_⟩
  · have hj := Placement.legal_place q.1 q.2 (hc.remote.join hf hu (ha i n))
    rw [place_join,place_focus,place_arm] at hj
    exact hj
  · intro i n
    have hm := (fits_inner hf i).arm hf (inner_size F i) w q n
    exact charge ((hm.internal F.ratio_ge F.cost_pos (Bill.arm_bound F.ratio_ge n)
      (pow_nonneg F.ratio.property.le _)).mono F.ratio.property F.cost_pos h.bounds.insert)
  intro i n
  have hm := (fits_inner hf i).pair hf (inner_size F i) w q n
  have hb : |-F.swell n| ≤ F.ratio.val^3 * (4*F.ratio.val^3)^n := by
    rw [abs_neg]
    exact Bill.arm_bound F.ratio_ge n
  exact pairCharge ((hm.internal F.ratio_ge F.cost_pos hb
    (pow_nonneg F.ratio.property.le _)).mono F.ratio.property F.cost_pos h.bounds.product)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
