module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen.Term

/-! The exterior factor and all local terms share the same moment budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen

open Critical Reference PowerSeries Finset WordJet
open Magnetic.Word.Survey (Sheet LocalDensity)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] {q : Letters A}
    {N k r : ℕ} {K : ℝ} {W : Sheet N A → Direction}
    {P : ↥(box N) → Sheet N A → Direction}

theorem potentials (h : LocalDensity q (order k) N r K W P) :
    Shield.Potentials univ (entries q (box (4*N))) univ (term W P) k (fee k K) := by
  have ht := h.localTerms
  have hK := fee_ge k ht.one
  refine ⟨ht.nonneg,ht.mass,ht.one.trans hK,?_,?_⟩
  · rintro (_|i) _ y hy
    · exact log_zero _
    · exact ht.zero i (mem_univ _) y hy
  rintro (_|i) _
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left h.moment
      (by unfold bill; positivity : 0 ≤ bill k ^ (k*(k*4))))
    rw [mul_sum]
    refine sum_le_sum fun y hy => ?_
    rw [mul_left_comm (bill k ^ _)]
    exact mul_le_mul_of_nonneg_left (log_moment (h.one y) k) (ht.nonneg y hy)
  exact le_trans (sum_le_sum fun y hy =>
    mul_le_mul_of_nonneg_left (cost_local (P i y) k) (ht.nonneg y hy))
      ((ht.moment i (mem_univ _)).trans hK)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen
end
