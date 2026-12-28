module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Free.Flow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Free.Orientation

/-! # Chart velocities acting at the two fixed points -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Chart

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

open Tier (Space basis turn basis_unit basis_inner)
open Tier.Ward (Velocity quadratic)
open Gap.Free.Motion (fromChart weights pull original translated response)
open Gap.Free (moved)
open scoped InnerProductSpace

open WardFlux.Single (Killing)
open Tier.Ward.Velocity (D K M P center)
open Grading (Action)

local notation "p₀" => basis 2

variable {E : Type} [AddCommGroup E] [Module ℝ E] {A : Action E}

/-- Evaluate the same field against a linear local charge, first
centered at zero and then centered at the unit pole. -/
structure ActsAtPair (A : Action E) (V : Point 2 → Point 2)
    (L R : Module.End ℝ E) : Prop where
  smooth : ContDiff ℝ ∞ V
  killing : Killing V
  first : ∀ (f : (Point 2 → Point 2) →ₗ[ℝ] ℝ) (g : E →ₗ[ℝ] ℝ) (x : E),
    (∀ v : Velocity, f v.field = g (v.act A x)) → f V = g (L x)
  second : ∀ (f : (Point 2 → Point 2) →ₗ[ℝ] ℝ) (g : E →ₗ[ℝ] ℝ) (x : E),
    (∀ v : Velocity, f (center p₀ v.field) = g (v.act A x)) → f V = g (R x)

def passive (A : Action E) (i : Fin 3) : Module.End ℝ E :=
  if i = 2 then -A.K 2 else A.K i

theorem translation_acts (A : Action E) (i : Fin 3) :
    ActsAtPair A (translation i) (Gap.Free.velocity (physical A) i) (passive A i) where
  smooth := translation_smooth i
  killing := translation_killing i
  first f g x h := by
    by_cases hi : i = 2
    · subst i
      rw [translation,ite_eq_left rfl,normal,map_neg,map_add,map_add,map_smul,h,h,h,
        Gap.Free.velocity,ite_eq_left rfl]
      simp only [physical,Velocity.act,LinearMap.add_apply,LinearMap.sub_apply,
        LinearMap.neg_apply,LinearMap.smul_apply,map_add,map_sub,map_neg,map_smul]
      abel
    rw [translation,ite_eq_right hi,transverse i hi,map_add,map_add,map_neg,map_smul,h,h,h,
      Gap.Free.velocity,ite_eq_right hi,physical_rotation]
    simp only [physical,Velocity.act,LinearMap.add_apply,LinearMap.sub_apply,
      LinearMap.neg_apply,LinearMap.smul_apply,map_add,map_sub,map_neg,map_smul]
    abel
  second f g x h := by
    rw [translation,passive]
    split
    · rw [map_neg,h,LinearMap.neg_apply,map_neg]
      rfl
    exact h _

theorem dilation_acts (A : Action E) :
    ActsAtPair A dilation (A.D + A.K 2) (-A.D + A.K 2) where
  smooth := dilation_smooth
  killing := dilation_killing
  first f g x h := by
    rw [dilation,map_add,h,h,LinearMap.add_apply,map_add]
    rfl
  second f g x h := by
    rw [dilation_center,map_add,map_neg,h,h,LinearMap.add_apply,LinearMap.neg_apply,map_add,map_neg]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Chart
end
