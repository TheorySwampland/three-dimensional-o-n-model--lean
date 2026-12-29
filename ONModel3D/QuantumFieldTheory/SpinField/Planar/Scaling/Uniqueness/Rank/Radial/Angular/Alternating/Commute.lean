module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Alternating

/-! Intertwining on each factor passes through tensoring and
symmetrizing by density of simple tensors in the completion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Filter UniformSpace
open scoped Topology InnerProductSpace TensorProduct

namespace Double

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem both_commute (T A B U V : H →L[ℝ] H)
    (ha : ∀ v, T (A v) = U (T v)) (hb : ∀ v, T (B v) = V (T v)) (v : Space H) :
    both T T (both A B v) = both U V (both T T v) := by
  refine ContinuousLinearMap.eqOn_closure_span (f := (both T T).comp (both A B))
    (g := (both U V).comp (both T T)) (s := atoms H) ?_
    (show v ∈ (Submodule.span ℝ (atoms H)).topologicalClosure from by rw [total]; trivial)
  rintro _ ⟨x,y,rfl⟩
  simp only [ContinuousLinearMap.comp_apply,both_simple,ha,hb]

theorem mixed_commute (T A B U V : H →L[ℝ] H)
    (ha : ∀ v, T (A v) = U (T v)) (hb : ∀ v, T (B v) = V (T v)) (v : Space H) :
    both T T (mixed A B v) = mixed U V (both T T v) := by
  simp only [mixed,smul_apply,add_apply,map_smul,map_add,
    both_commute T A B U V ha hb,both_commute T B A V U hb ha]

theorem both_twice (T : H →L[ℝ] H) (ht : ∀ x, T (T x) = x) (v : Space H) :
    both T T (both T T v) = v := by
  refine ContinuousLinearMap.eqOn_closure_span (f := (both T T).comp (both T T))
    (g := ContinuousLinearMap.id ℝ (Space H)) (s := atoms H) ?_
    (show v ∈ (Submodule.span ℝ (atoms H)).topologicalClosure from by rw [total]; trivial)
  rintro _ ⟨x,y,rfl⟩
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,both_simple,ht]

end Double

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
