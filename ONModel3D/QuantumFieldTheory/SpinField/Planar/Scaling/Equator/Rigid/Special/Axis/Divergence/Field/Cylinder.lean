module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Moderate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Exterior.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Component

/-! A bounded continuous reading of vector tests is a moderate function of the
scalar components of these tests. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open Critical QFTInfra.Foundation
open Recovery.Strong.Exterior (Cylinder)

theorem cylinder_values {U : Set (Point 2)} {X : Field 2 → ℝ} (hX : Cylinder U X) :
    ∃ (L : Type) (_ : Fintype L) (col : L → Fin 2) (g : L → RealTest) (h : (L → ℝ) → ℝ),
      (∀ l, HasCompactSupport ⇑(g l)) ∧ Moderate h ∧ ∀ ω, X ω = h (values col g ω) := by
  obtain ⟨s,P,rfl⟩ := hX
  refine ⟨↥s × Fin 2,inferInstance,Prod.snd,fun l => projectTest (N := 2) l.2 l.1.val.val,
    fun y => P fun f => y (f,0) + y (f,1),fun l => ?_,⟨?_,‖P‖,0,norm_nonneg _,fun y => ?_⟩,fun ω => ?_⟩
  · have h := l.1.val.property.1
    exact h.comp_left (g := fun y : SpinSpace 2 => y l.2) rfl
  · exact P.continuous.comp (continuous_pi fun f =>
      (continuous_apply (f,(0 : Fin 2))).add (continuous_apply (f,(1 : Fin 2))))
  · rw [pow_zero,mul_one]
    exact P.norm_coe_le_norm _
  refine congrArg P (funext fun f => ?_)
  change ω f.val.val = _
  conv_lhs => rw [← sum_component_project f.val.val,map_sum]
  exact Fin.sum_univ_two _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
end
