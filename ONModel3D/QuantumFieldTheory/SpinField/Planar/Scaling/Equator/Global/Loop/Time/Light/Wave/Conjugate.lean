module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Chart

/-! The coordinate change intertwines the local operators and their
adjoints on the completed spaces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Wave.Chart

open Filter Ultra

variable {ι : Type*} {U : Ultrafilter ι} {E F : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedAddCommGroup (F i)]
    [∀ i, InnerProductSpace ℂ (E i)] [∀ i, InnerProductSpace ℂ (F i)]
    (c : Chart U E F)

def lift (X : operators E) : operators F :=
  ⟨fun i => (c.row i).comp ((X.val i).comp (c.reverse.row i)), by
    obtain ⟨C,hC⟩ := X.property
    refine ⟨C, fun i => le_trans ?_ (hC i)⟩
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    exact (c.row_le i _).trans (((X.val i).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (c.reverse.row_le i x) (norm_nonneg _)))⟩

theorem lift_apply (X : operators E) {i : ι} (hi : c.good i) (x : E i) :
    (c.lift X).val i (c.iso i hi x) = c.iso i hi (X.val i x) := by
  change c.row i (X.val i (c.reverse.row i _)) = _
  rw [c.row_apply hi, c.reverse.row_apply hi]
  simp only [reverse, LinearIsometryEquiv.symm_apply_apply]

theorem operator_lift (X : operators E) (x : Ultra.Space U E) :
    operator U (c.lift X) (c.unitary x) = c.unitary (operator U X x) := by
  refine (dense_vector U).induction_on (p := fun z =>
    operator U (c.lift X) (c.unitary z) = c.unitary (operator U X z)) x
      (isClosed_eq ((operator U (c.lift X)).continuous.comp c.unitary.continuous)
        (c.unitary.continuous.comp (operator U X).continuous)) ?_
  intro a
  rw [unitary_vector, operator_vector, operator_vector, unitary_vector]
  apply vector_eq
  filter_upwards [c.large] with i hi
  rw [act_apply, push_apply _ _ hi, push_apply _ _ hi, act_apply, lift_apply _ _ hi]

theorem operator_lift_eq (X : operators E) :
    operator U (c.lift X) = c.unitary.conjStarAlgEquiv (operator U X) := by
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := c.unitary.surjective x
  rw [c.operator_lift, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.symm_apply_apply]

theorem star_operator_lift (X : operators E) (x : Ultra.Space U E) :
    star (operator U (c.lift X)) (c.unitary x) = c.unitary (star (operator U X) x) := by
  rw [c.operator_lift_eq, ← map_star, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.symm_apply_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Wave.Chart
end
