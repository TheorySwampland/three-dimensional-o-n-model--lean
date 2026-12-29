module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Operator

/-! # Adjoints in the completed product -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Ultra

open Filter
open scoped Topology InnerProductSpace

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)] (U : Ultrafilter ι)

theorem operator_adjoint {A B : operators E}
    (h : ∀ᶠ i in U, B.val i = star (A.val i)) : operator U B = star (operator U A) := by
  apply operator_ext
  intro x
  apply (dense_vector U).eq_of_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
    operator_vector,operator_vector]
  apply tendsto_nhds_unique (inner_vector U y (act B x))
  refine (inner_vector U (act A y) x).congr' ?_
  filter_upwards [h] with i hi
  rw [act_apply,act_apply,hi,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Ultra
end
