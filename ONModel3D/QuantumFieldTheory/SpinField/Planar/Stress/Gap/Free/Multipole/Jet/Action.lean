module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Jet.Test
import Mathlib.Tactic.Module

/-! # The differential action on smooth magnetic sections -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Multipole.Jet

open Filter Tier Grading QFTInfra.Foundation
open Tier.Ward (Velocity)
open scoped ContDiff InnerProductSpace Topology Classical

variable {W H : Type} [AddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable (A : Action W) (δ : ℝ) (v : Velocity)

def nextMap (F : Section W H) : W →ₗ[ℝ] Point 2 → H where
  toFun x z := if Good z then value A δ v F x z else 0
  map_add' := by
    intro x y
    funext z
    by_cases hz : Good z
    · simp only [ite_eq_left hz,Pi.add_apply,value,map_add,
        fderiv_add (diff F x hz) (diff F y hz),add_apply,smul_add]
      abel
    simp only [ite_eq_right hz,Pi.add_apply,add_zero]
  map_smul' := by
    intro c x
    funext z
    by_cases hz : Good z
    · simp only [ite_eq_left hz,Pi.smul_apply,value,map_smul,RingHom.id_apply,
        fderiv_const_smul_field,smul_apply]
      module
    simp only [ite_eq_right hz,Pi.smul_apply,smul_zero]

def nextSection (F : Section W H) : Section W H :=
  ⟨nextMap A δ v F,fun x _ => ⟨fun hz => (smooth_value A δ v F x hz).congr_of_eventuallyEq
    (hz.near.mono fun _ h => ite_eq_left h),fun h => ite_eq_right h⟩⟩


theorem next_eq (F : Section W H) (x : W) {z : Point 2} (hz : Good z) :
    (nextSection A δ v F).val x z = value A δ v F x z := ite_eq_left hz

def advance : Module.End ℝ (Section W H) where
  toFun := nextSection A δ v
  map_add' := by
    intro F G
    apply ext
    intro x z hz
    change _ = (nextSection A δ v F).val x z + (nextSection A δ v G).val x z
    simp only [next_eq _ _ _ _ _ hz,value,Submodule.coe_add,LinearMap.add_apply,
      Pi.add_apply,fderiv_add (diff F x hz) (diff G x hz),add_apply,smul_add]
    abel
  map_smul' := by
    intro c F
    apply ext
    intro x z hz
    change _ = c • (nextSection A δ v F).val x z
    simp only [next_eq _ _ _ _ _ hz,value,Submodule.coe_smul_of_tower,LinearMap.smul_apply,
      Pi.smul_apply,fderiv_const_smul_field,smul_apply]
    module

theorem advance_eq (F : Section W H) (x : W) {z : Point 2} (hz : Good z) :
    (advance A δ v F).val x z = value A δ v F x z := ite_eq_left hz

theorem advance_near (F : Section W H) (x : W) {z : Point 2} (hz : Good z) :
    (advance A δ v F).val x =ᶠ[𝓝 z] value A δ v F x :=
  hz.near.mono fun _ h => advance_eq A δ v F x h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Multipole.Jet
end
