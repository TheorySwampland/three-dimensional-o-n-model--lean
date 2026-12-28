module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action.Change

/-! A prediction followed by inverse substitution needs only constant-test equations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action

open Finset MvPowerSeries

variable {ι E F G : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]

namespace Series

variable [Fintype ι] [DecidableEq ι] {a b : ι → MvPowerSeries ι ℝ}

variable {A : (ι →₀ ℕ) → E →ₗ[ℝ] E}
    {v : Series ι E →ₗ[MvPowerSeries ι ℝ] MvPowerSeries ι ℝ}

/-- Pull back the posterior prediction by the previous detector coordinate. -/
def backward (b : ι → MvPowerSeries ι ℝ) (A : (ι →₀ ℕ) → E →ₗ[ℝ] E) :
    Series ι E →+ Series ι E :=
  (change b).comp (lift A).toAddMonoidHom

theorem backward_initial (hb : ∀ i, constantCoeff (b i) = 0) (x : Series ι E) :
    term 0 (backward b A x) = A 0 (term 0 x) :=
  (change_initial hb _).trans (lift_initial _ x)

omit [DecidableEq ι] in
theorem undo (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0)
    (hab : ∀ i, subst a (b i) = X i) (p : MvPowerSeries ι ℝ) :
    subst a (subst b p) = p := by
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hb)
    (hasSubst_of_constantCoeff_zero ha),funext hab,subst_self]
  rfl

def transport (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0)
    (hab : ∀ i, subst a (b i) = X i)
    (A : (ι →₀ ℕ) → E →ₗ[ℝ] E) (v : Series ι E →ₗ[MvPowerSeries ι ℝ] MvPowerSeries ι ℝ) :
    Series ι E →ₗ[MvPowerSeries ι ℝ] MvPowerSeries ι ℝ where
  toFun x := subst a (v (backward b A x))
  map_add' x y := by rw [map_add,map_add,subst_add (hasSubst_of_constantCoeff_zero ha)]
  map_smul' p x := by
    change subst a (v (change b (lift A (p • x)))) = p • subst a (v (change b (lift A x)))
    rw [map_smul,change_smul hb,map_smul,smul_eq_mul,
      subst_mul (hasSubst_of_constantCoeff_zero ha),undo ha hb hab,smul_eq_mul]

theorem reverse (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0)
    (hab : ∀ i, subst a (b i) = X i)
    (he : ∀ e, v (embed e) = subst a (v (backward b A (embed e)))) (x : Series ι E) :
    v x = subst a (v (backward b A x)) :=
  DFunLike.congr_fun (scalar_ext (U := transport ha hb hab A v) he) x

end Series

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action
end
