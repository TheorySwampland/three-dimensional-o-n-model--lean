module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Local

/-! # Independent readings at fixed geometry

The positions include the private offset, which is held fixed in the
independence statement. Each group reads its own finite set of marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height

open MeasureTheory QFTInfra.Foundation StatisticalMechanics
open Root (embed nearest phase offsetLaw)

open ProbabilityTheory

def observe (V : Finset (Point 2)) (b : Table) (x : ↥V) : ℝ := value b x.val

private def extend (V : Finset (Point 2)) (u : ↥(indices V) → unitInterval) : Table :=
  fun j => if hj : j ∈ indices V then u ⟨j,hj⟩ else 0

private theorem measurable_extend (V : Finset (Point 2)) : Measurable (extend V) := by
  refine Measurable.of_eval fun j => ?_
  by_cases hj : j ∈ indices V
  · simp only [extend,dite_eq_left hj]
    exact measurable_pi_apply _
  · simp only [extend,dite_eq_right hj]
    exact measurable_const

theorem measurable_observe (V : Finset (Point 2)) : Measurable (observe V) :=
  Measurable.of_eval fun _ => measurable_value.comp (measurable_id.prodMk measurable_const)

private theorem extend_eq (V : Finset (Point 2)) :
    (observe V ∘ extend V) ∘ (fun b : Table => fun j : ↥(indices V) => b j.val) = observe V := by
  funext b x
  apply value_depends x.val
  intro i hi
  have hm : i ∈ indices V := Finset.mem_biUnion.mpr ⟨x.val, x.property, hi⟩
  simp only [extend,dite_eq_left hm]

theorem independent_observations {V W : Finset (Point 2)}
    (h : ∀ x ∈ V, ∀ y ∈ W, 8 ≤ ‖x-y‖) :
    IndepFun (observe V) (observe W) uniform := by
  have ht := (independent_indices h).comp
    ((measurable_observe V).comp (measurable_extend V))
    ((measurable_observe W).comp (measurable_extend W))
  rw [extend_eq, extend_eq] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height
end
