module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Restriction

/-! An exterior word commutes with stationary single-site expectation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Submodule
open scoped Classical RealInnerProductSpace Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {S T : Finset Site} {i : Site}

theorem residual_cut (h : i ∉ S) (x : ↥S → A) {f : Hilbert q} (hf : f ∈ residual q i) :
    cut S x f ∈ residual q i := by
  intro T ht y
  rw [← cut_inner,(Hilbert.tests q).split T (T ∪ S) subset_union_left y]
  change ⟪restrict q S x (∑ z : ↥(T ∪ S) → A with project subset_union_left z = y,
    (Hilbert.tests q).word (T ∪ S) z),f⟫ = 0
  rw [map_sum,sum_inner]
  refine sum_eq_zero fun z _ => ?_
  change ⟪cut S x ((Hilbert.tests q).word (T ∪ S) z),f⟫ = 0
  rw [cut_word subset_union_right]
  split
  · exact hf (T ∪ S) (by simp [ht,h]) z
  exact inner_zero_left _

theorem condition_cut (h : i ∉ S) (x : ↥S → A) (f : Hilbert q) :
    condition q i (cut S x f) = cut S x (condition q i f) := by
  have hr : f - condition q i f ∈ residual q i := by
    intro T ht y
    rw [inner_sub_right,condition_inner ht,sub_self]
  refine eq_starProjection_of_mem_orthogonal ?_ ?_
  · intro g hg
    rw [← cut_inner]
    exact (residual q i)ᗮ.starProjection_apply_mem f _ (residual_cut h x hg)
  change restrict q S x f - restrict q S x (condition q i f) ∈ (residual q i)ᗮᗮ
  rw [← map_sub]
  exact le_orthogonal_orthogonal _ (residual_cut h x hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
