module

public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! A bound for finite linear combinations extends the assignment on
the closed span. Orthogonal projection handles its complement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular


variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : Type} {L : ℝ}

theorem extend (F G : A → H) (hL : 0 < L)
    (h : ∀ {I : Type} [Fintype I] (w : I → A) (c : I → ℝ),
      ‖∑ i, c i • G (w i)‖ ≤ L * ‖∑ i, c i • F (w i)‖) :
    ∃ T : H →L[ℝ] H, ‖T‖ ≤ L ∧ ∀ a, T (F a) = G a := by
  let W := (Finsupp.linearCombination ℝ F).range.topologicalClosure
  let : CompleteSpace W :=
    (Finsupp.linearCombination ℝ F).range.isClosed_topologicalClosure.completeSpace_coe
  let J := (Finsupp.linearCombination ℝ F).codRestrict W fun p =>
    Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ p)
  have hd : DenseRange J := by
    intro x
    apply closure_subtype.mpr
    rw [← Set.range_comp]
    exact x.property
  let U := Finsupp.linearCombination ℝ G
  have hb (p : A →₀ ℝ) : ‖U p‖ ≤ L * ‖J p‖ := by
    have he (V : A → H) :
        Finsupp.linearCombination ℝ V p = ∑ i : p.support, p i.val • V i.val := by
      rw [Finsupp.linearCombination_apply,Finsupp.sum,← Finset.sum_attach p.support,
        ← Finset.univ_eq_attach]
    change ‖Finsupp.linearCombination ℝ G p‖ ≤ L * ‖Finsupp.linearCombination ℝ F p‖
    rw [he,he]
    exact h _ _
  let T := (U.extendOfNorm J).comp W.orthogonalProjectionOnto
  refine ⟨T,T.opNorm_le_bound hL.le (fun x => ?_),fun a => ?_⟩
  · exact (LinearMap.norm_extendOfNorm_apply_le hd L hb (W.orthogonalProjectionOnto x)).trans
      (mul_le_mul_of_nonneg_left (W.norm_orthogonalProjectionOnto_apply_le x) hL.le)
  have ht (p : A →₀ ℝ) : T (Finsupp.linearCombination ℝ F p) = U p := by
    change U.extendOfNorm J (W.orthogonalProjectionOnto (J p).val) = U p
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    exact LinearMap.extendOfNorm_eq hd ⟨L,hb⟩ p
  simpa only [U,Finsupp.linearCombination_single,one_smul] using ht (Finsupp.single a 1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
