module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Paired
import Mathlib.Tactic.Ring

/-! The two parts of the differentiated series contribute i and
m+1-i at the same position, including the endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Finset
open scoped Classical

variable {G V : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Operation G} {r k m n l : ℕ} {T : ℕ → ℕ → G →ₗ[ℝ] ℝ}
    {P : ℕ → ℕ → G}

namespace Operation

theorem Paired.derivative (h : D.Paired r T) (P : ℕ → ℕ → G)
    (hP : ∀ k < r, ∀ m, P (k+1) m = ((m+1:ℕ):ℝ) • D.relax k (P k (m+1)) +
      ∑ i ∈ range (m+1), D.insert k i (P k (m-i))) (hk : k < r) (m : ℕ) :
    readJet T P (k+1) m = ((m+1:ℕ):ℝ) * readJet T P k (m+1) := by
  let f := fun i => T k (m+1-i) (P k i)
  have ha : (∑ i ∈ range (m+1), ((i+1:ℕ):ℝ) * T k (m-i) (P k (i+1))) =
      ∑ i ∈ range (m+1+1), (i:ℝ) * f i := by
    rw [sum_range_succ' (fun i => (i:ℝ) * f i) (m+1),Nat.cast_zero,zero_mul,add_zero]
    simp only [f,Nat.add_sub_add_right]
  have hb : (∑ i ∈ range (m+1), ((m-i+1:ℕ):ℝ) * T k (m-i+1) (P k i)) =
      ∑ i ∈ range (m+1+1), ((m+1-i:ℕ):ℝ) * f i := by
    rw [sum_range_succ _ (m+1),Nat.sub_self,Nat.cast_zero,zero_mul,add_zero]
    refine sum_congr rfl fun i hi => ?_
    have ht := mem_range.mp hi
    unfold f
    rw [show m+1-i = m-i+1 by omega]
  simp only [readJet,hP k hk,map_add,map_smul,smul_eq_mul,h.relax k hk,map_sum,sum_add_distrib]
  rw [h.terms P hk,ha,hb,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have ht := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [← add_mul,← Nat.cast_add,Nat.add_sub_of_le ht]

end Operation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
