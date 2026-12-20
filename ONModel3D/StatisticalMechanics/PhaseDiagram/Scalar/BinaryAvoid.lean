module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.BinaryTest
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Flip
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Mismatch

/-! The open component avoids a set with mass bounded by twice the
two-copy mismatch probability, continuity/scalar-variance/finite.md (5). -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Binary

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit (BoxConfig)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin

theorem clusters_avoid {β : ℝ} (hb : 0 ≤ β) (x y : Site) {l : ℕ} {U : Finset Site}
    (hu : U ⊆ box l) :
    (clusters β l x y).real {o | Disjoint (component o) (U : Set Site)} ≤
      2 * mismatch (Ising.plusLaw β l) U := by
  let p := atom l x + atom l y
  let F (η : BoxConfig l) : ℝ := if (∑ z ∈ U, monomial (atom l z) η) ≤ 0 then 1 else 0
  have hf (η : BoxConfig l) : 0 ≤ F η := ite_nonneg zero_le_one le_rfl
  rw [clusters_tone hb, mismatch_formula β hu, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  calc
    _ ≤ 2 * ∑ o : Bits l, ∑ η, F η * tone β o p η := by
      rw [Finset.mul_sum]
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset (fun o : Bits l => o ∈ {w | Disjoint (component w) (U : Set Site)})
          Finset.univ)
        (fun o _ _ => mul_nonneg (by norm_num) (Finset.sum_nonneg fun η _ =>
          mul_nonneg (hf η) (tone_nonneg hb o p η))))
      refine Finset.sum_le_sum fun o ho => ?_
      simpa only [Finset.sum_filter, F, ite_mul, one_mul, zero_mul] using
        tone_avoid hb o p U (Finset.mem_filter.mp ho).2
    _ ≤ _ := by
      rw [tone_test]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ =>
        Finset.sum_le_sum fun τ _ => ?_) (by norm_num)
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
        (Real.exp_pos _).le) (Real.exp_pos _).le
      exact mul_le_of_le_one_right (hf (multiplySpins σ τ))
        ((le_abs_self _).trans_eq (monomial_abs p σ))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Binary
end
