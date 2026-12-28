module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action.Backward

/-! A transported signed law reads variable tests with the inverse detector coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action

open Finset MvPowerSeries

variable {ι E F G : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]

namespace Series

variable [Fintype ι] [DecidableEq ι] {a b : ι → MvPowerSeries ι ℝ}

/-- On ordinary tests the law is transported by detector substitution.
On a variable test this same identity includes the inverse substitution
on the test. -/
theorem transfer (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0)
    (hab : ∀ i, subst a (b i) = X i)
    {v w : Series ι E →ₗ[MvPowerSeries ι ℝ] MvPowerSeries ι ℝ}
    (he : ∀ x, w (embed x) = subst a (v (embed x))) (x : Series ι E) :
    w x = subst a (v (change b x)) := by
  let T : Series ι E →ₗ[MvPowerSeries ι ℝ] MvPowerSeries ι ℝ := {
    toFun := fun y => subst a (v (change b y))
    map_add' := fun y z => by rw [map_add,map_add,subst_add (hasSubst_of_constantCoeff_zero ha)]
    map_smul' := fun p y => by
      rw [change_smul hb,map_smul,smul_eq_mul,subst_mul (hasSubst_of_constantCoeff_zero ha),
        undo ha hb hab,RingHom.id_apply,smul_eq_mul] }
  refine DFunLike.congr_fun (scalar_ext (T := w) (U := T) ?_) x
  intro e
  change w (embed e) = subst a (v (change b (embed e)))
  rw [change_embed hb,he]

end Series

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action
end
