module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Causal

/-! A causal convolution between two constant operators. On a single input its values recover the original coefficient maps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot

open Line

namespace Causal

variable {E G H K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    {T : Line E →L[ℝ] Line G} {A : ℕ → E →L[ℝ] G} (h : Causal T A)

private theorem commute (L : E →L[ℝ] G) (x : Line E) :
    move 0 L (move (-1) 1 x) = move (-1) 1 (move 0 L x) := by
  apply BoundedContinuousFunction.ext
  intro n
  simp only [move_apply,sub_zero]
  rfl

include h

theorem splice (L : G →L[ℝ] H) (R : K →L[ℝ] E) :
    Causal ((move 0 L).comp (T.comp (move 0 R))) (fun j => L.comp ((A j).comp R)) := by
  constructor
  · intro x
    simp only [ContinuousLinearMap.comp_apply,commute,h.shift]
  intro x hx n
  have hv (m) (hm : m < 0) : move 0 R x m = 0 := by rw [move_apply,sub_zero,hx _ hm,map_zero]
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,move_apply,sub_zero,
    h.finite _ hv,history,map_sum,history]
  exact Finset.sum_congr rfl fun j _ => by rw [move_apply,sub_zero]; rfl

omit h in
private theorem initial (x : E) (m : ℤ) (hm : m < 0) : atom x m = 0 := by
  rw [atom_apply,ite_eq_right hm.ne]

theorem before (x : E) {m : ℤ} (hm : m ≤ 0) : T (atom x) m = 0 := by
  rw [h.finite _ (initial x) m,history_nonpos _ _ hm]

theorem single (x : E) (n : ℕ) : T (atom x) ((n:ℤ)+1) = A n x := by
  rw [h.finite _ (initial x),history,show ((n:ℤ)+1).toNat = n+1 by omega,
    Finset.sum_eq_single n]
  · rw [sub_self,atom_apply,ite_eq_left rfl]
    rfl
  · intro j _ hj
    rw [atom_apply,ite_eq_right (by omega),map_zero]
  · exact fun hn => (hn (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim

end Causal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot
end
