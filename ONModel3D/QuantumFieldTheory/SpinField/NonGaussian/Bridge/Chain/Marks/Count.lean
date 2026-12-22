module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks.Active
public import Mathlib.Data.Nat.Choose.Sum

/-! Expand in the number of chains carrying probes. All unused chains act together on the terminal reading and no more than the number of probes can be active. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks

open MeasureTheory Filter Set
open scoped ENNReal Topology
variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J]
  {b c : Kernel I} {F H : Reading I} {q r u : I → ℝ} {v : J → I → ℝ≥0∞}
  {S T : Finset J} {k n j : ℕ}

open Finset hiding range

theorem binomial (b : Kernel I) (v : J → I → ℝ≥0∞) (k : ℕ) (S : Finset J)
    (hf : Measurable F) (q : I → ℝ) :
    counted b v k S F q = ∑ j ∈ Finset.range (k+1), (k.choose j:ℝ≥0∞) *
      active b v j S (iterate b (k-j) F) q := by
  induction k generalizing S q with
  | zero => simp [counted,active,iterate]
  | succ k ih =>
    let L (j : ℕ) (U : Finset J) := active b v j U (iterate b (k-j) F)
    have hm (j : ℕ) (U : Finset J) : Measurable (L j U) :=
      active_measurable b v _ U (measurable_iterate _ hf _)
    have hh (c : Kernel I) (U : Finset J) : act c (counted b v k U F) q =
        ∑ j ∈ Finset.range (k+1), (k.choose j:ℝ≥0∞) * act c (L j U) q := by
      rw [funext (ih U),act_sum _ _ (f := fun j r => (k.choose j:ℝ≥0∞) * L j U r)
        (fun j _ => (hm j U).const_mul _)]
      exact sum_congr rfl fun j _ => act_scale _ (hm j U) _ _
    rw [counted_succ,Finset.sum_choose_succ_mul (fun j n => active b v j S (iterate b n F) q)]
    simp_rw [hh]
    congr 1
    · refine sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      rw [show k+1-j = k-j+1 by omega,iterate,← active_comm _ _ _ _ _ (measurable_iterate _ hf _)]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun j _ => by rw [active,Finset.mul_sum]

theorem active_le (b : Kernel I) (v : J → I → ℝ≥0∞) (j : ℕ) (S : Finset J)
    (hf : Measurable F) (q : I → ℝ) :
    active b v j S F q ≤ counted b v j S F q := by
  rw [binomial _ _ _ _ hf]
  exact le_trans (le_of_eq (by simp [iterate] :
    active b v j S F q = (j.choose j:ℝ≥0∞) * active b v j S (iterate b (j-j) F) q))
    (single_le_sum (f := fun m => (j.choose m:ℝ≥0∞) * active b v m S (iterate b (j-m) F) q)
      (fun _ _ => zero_le) (Finset.mem_range.mpr (Nat.lt_succ_self _)))

theorem truncate (b : Kernel I) (v : J → I → ℝ≥0∞) (k : ℕ) (S : Finset J)
    (hf : Measurable F) (q : I → ℝ) :
    counted b v k S F q = ∑ j ∈ Finset.range (S.card+1), (k.choose j:ℝ≥0∞) *
      active b v j S (iterate b (k-j) F) q := by
  rw [binomial _ _ _ _ hf]
  rcases le_total k S.card with hh|hh
  · exact sum_subset (range_mono (Nat.succ_le_succ hh)) fun j _ hj => by
      rw [Nat.choose_eq_zero_of_lt (by simp at hj;omega),Nat.cast_zero,zero_mul]
  symm
  exact sum_subset (range_mono (Nat.succ_le_succ hh)) fun j _ hj => by
    rw [active_zero _ _ (by simp at hj;omega),Pi.zero_apply,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks
end
