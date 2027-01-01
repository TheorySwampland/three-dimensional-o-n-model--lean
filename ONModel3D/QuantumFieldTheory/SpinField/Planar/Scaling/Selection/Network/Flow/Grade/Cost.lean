module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Disjoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Outer

/-! The first mark of an arm costs no extra power. Each subsequent mark earns the full price on the strong sheet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open Slot

variable {κ : Type} {F : Frame κ} {o : F.Tables} (t : Gain F o)

theorem total_join (v w : Family) : total (join v w) = total v + total w := by
  unfold total join
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right]

theorem arm_height (F : Frame κ) (v w : Family) (n : ℕ) :
    n ≤ total (join v (Slot.arm F n w)) + 1 := by
  let q : Sphere := (0,Slot.scale F n)
  have h := count_le (Flow.ring q n)
  rw [count_ring] at h
  rw [Slot.arm,total_join,total_join]
  exact h.trans (Nat.add_le_add ((Nat.le_add_right _ _).trans (Nat.le_add_left _ _))
    (card_ring q n))

theorem value_le (F : Frame κ) (o : F.Tables) (η : Wide) (w : Family) :
    |value F.cost F.period_pos o η.width w| ≤
      max 1 ‖o‖ * load F.ratio.val F.cost η.val w := by
  rw [value]
  by_cases h : w.1 = 0
  · rw [ite_eq_left h,abs_one]
    refine one_le_mul_of_one_le_of_one_le (le_max_left _ _) ?_
    have he : IsEmpty (Fin w.1) := by rw [h]; infer_instance
    have hc : count w.2 = 0 := Finset.sum_of_isEmpty _
    have hcost : F.cost^w.1 = 1 := by rw [h,pow_zero]
    rw [load,hc,hcost,pow_zero,mul_one,one_mul]
    exact Real.one_le_exp (mul_nonneg η.nonneg (zero_le_one.trans (expense_nonneg _ _)))
  rw [ite_eq_right h,abs_mul,abs_of_pos (load_pos F.ratio.property F.cost_pos _ _),mul_comm]
  exact mul_le_mul_of_nonneg_right ((out_bound o _).trans (le_max_right _ _))
    (load_pos F.ratio.property F.cost_pos _ _).le

namespace Gain

def actual (η : Wide) (x : Table.Map F.Tone) : Family → ℝ :=
  value F.cost F.period_pos (F.put o η.width (t.down x)) η.width

theorem value_bound (η : Wide) (x : Table.Map F.Tone) (w : Family) :
    t.a^total w * |t.actual η x w| ≤
      max 1 ‖F.put t.sheet η.width x‖ * load F.ratio.val F.cost η.val w := by
  have hp := pow_pos (zero_lt_one.trans_le t.one) (total w)
  rw [actual,← t.down_put,value_discount,boost,inv_pow,abs_mul,abs_of_pos (inv_pos.mpr hp),
    mul_inv_cancel_left₀ hp.ne']
  exact value_le F _ η w

end Gain

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
