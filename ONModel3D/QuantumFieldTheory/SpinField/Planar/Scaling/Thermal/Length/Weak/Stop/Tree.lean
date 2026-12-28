module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Choose.Draw

/-! Summation on strict spatial prefixes. If each node pays its
own expense and the balances of its children out of its current
balance, the total expense is at most the initial balance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open MeasureTheory NonGaussian NonGaussian.Bridge
open scoped ENNReal

namespace Stop

variable {I E : Type} [Fintype I]

private theorem finite_tree (cost cap : List I → ℝ≥0∞)
    (h : ∀ u, cost u + ∑ i, cap (u ++ [i]) ≤ cap u) (n : ℕ) (u : List I) :
    (∑' v : List I, if v.length < n then cost (u ++ v) else 0) ≤ cap u := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    rw [tsum_list]
    simp only [List.length_nil,Nat.succ_pos,ite_true,List.length_cons,Nat.succ_lt_succ_iff,
      List.append_nil]
    refine le_trans (add_le_add le_rfl (Finset.sum_le_sum (fun i _ => ?_))) (h u)
    simpa only [List.append_assoc,List.singleton_append] using ih (u ++ [i])

theorem tree (cost cap : List I → ℝ≥0∞)
    (h : ∀ u, cost u + ∑ i, cap (u ++ [i]) ≤ cap u) :
    ∑' u, cost u ≤ cap [] := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun T => ?_
  let n := T.sup List.length + 1
  refine le_trans ?_ (finite_tree cost cap h n [])
  rw [tsum_eq_iSup_sum]
  refine le_iSup_of_le T ?_
  refine Finset.sum_le_sum fun u hu => ?_
  have hn : u.length < n := Nat.lt_succ_of_le (Finset.le_sup hu)
  rw [ite_eq_left hn,List.nil_append]

end Stop
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
