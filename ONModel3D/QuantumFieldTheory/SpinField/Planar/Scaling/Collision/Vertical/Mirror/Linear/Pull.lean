module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.Mirror.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.Linear

/-! Pull a linear form back along the reflection of both lists of a
term. The action on a signed vector is the finite sum over its terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical

def pull (n : ℕ) (f : Form) : Form where
  toFun V := f (reflect n V)
  map_add' U V := by simp only [reflect, form_act, Cloud.sum_add]
  map_smul' c V := by simp only [reflect, form_act, Cloud.sum_smul, RingHom.id_apply, smul_eq_mul]

theorem pull_apply (n : ℕ) (f : Form) (V : Cloud.Vector) :
    pull n f V = f (reflect n V) := rfl

theorem pull_pure (n : ℕ) (f : Form) (t : Cloud.Term) :
    pull n f (Cloud.pure t) = f (Cloud.pure (imageTerm n t)) := by
  rw [pull_apply, reflect, form_act, Cloud.sum_pure]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical
end
