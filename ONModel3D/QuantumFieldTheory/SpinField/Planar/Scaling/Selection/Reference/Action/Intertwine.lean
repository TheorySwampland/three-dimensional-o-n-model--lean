module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action.Twist

/-! Extend local conditioning identities through the semilinear posterior operation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action

open Finset MvPowerSeries

variable {ι E F G : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]

namespace Series

variable [Fintype ι] [DecidableEq ι] {a b : ι → MvPowerSeries ι ℝ}

theorem intertwine (hb : ∀ i, constantCoeff (b i) = 0)
    (A : (ι →₀ ℕ) → E →ₗ[ℝ] E)
    (T U V W : Module.End (MvPowerSeries ι ℝ) (Series ι E))
    (he : ∀ e, T (backward b A (U (embed e))) = V (backward b A (W (embed e))))
    (x : Series ι E) :
    T (backward b A (U x)) = V (backward b A (W x)) := by
  refine twisted_ext
    (T := T.toAddMonoidHom.comp ((backward b A).comp U.toAddMonoidHom))
    (U := V.toAddMonoidHom.comp ((backward b A).comp W.toAddMonoidHom))
    hb ?_ ?_ he x
  · intro i y
    change T (backward b A (U (_ • y))) = b i • T (backward b A (U y))
    rw [map_smul,backward_X hb,map_smul]
  intro i y
  change V (backward b A (W (_ • y))) = b i • V (backward b A (W y))
  rw [map_smul,backward_X hb,map_smul]

theorem commute_on_tests (T U : Module.End (MvPowerSeries ι ℝ) (Series ι E))
    (he : ∀ e, T (U (embed e)) = U (T (embed e))) (x : Series ι E) :
    T (U x) = U (T x) :=
  DFunLike.congr_fun (lift_ext (T := T.comp U) (U := U.comp T) he) x

theorem repeat_on_tests (T : Module.End (MvPowerSeries ι ℝ) (Series ι E))
    (he : ∀ e, T (T (embed e)) = T (embed e)) (x : Series ι E) :
    T (T x) = T x :=
  DFunLike.congr_fun (lift_ext (T := T.comp T) (U := T) he) x

end Series

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action
end
