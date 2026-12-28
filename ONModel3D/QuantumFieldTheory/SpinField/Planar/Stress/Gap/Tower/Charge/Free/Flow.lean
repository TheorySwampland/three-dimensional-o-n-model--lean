module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Reading.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Chart

/-! # Two centered descriptions of the chart velocities -/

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

open WardFlux (specialField jac)
open WardFlux.Single (Killing)
open Tier.Ward.Velocity (D K M P center)

local notation "p₀" => basis 2
local notation "e₂" => (axis (d := 2) 2)

/-- A chart translation is a signed special conformal field when
centered at the second point. -/
def translation (i : Fin 3) : Point 2 → Point 2 :=
  if i = 2 then -(center p₀ (K 2).field) else center p₀ (K i).field

def dilation : Point 2 → Point 2 := D.field + (K 2).field

theorem center_apply (V : Point 2 → Point 2) (x : Point 2) :
    center p₀ V x = V (x-e₂) := rfl

theorem radius_sub (x : Point 2) : radius (x-e₂)^2 = radius x^2 - 2*x 2 + 1 := by
  rw [Geometry.radius_sq,Geometry.radius_sq]
  simp [dotProduct,Fin.sum_univ_three,axis]
  ring

theorem normal :
    center p₀ (K 2).field = (P 2).field + (2:ℝ) • D.field + (K 2).field := by
  funext x j
  simp only [center_apply,Velocity.field,specialField,Pi.neg_apply,Pi.add_apply,
    Pi.sub_apply,Pi.smul_apply,id_eq,smul_eq_mul,radius_sub]
  simp only [axis,Pi.single_eq_same]
  ring

theorem transverse (i : Fin 3) (hi : i ≠ 2) :
    center p₀ (K i).field = -(P i).field + (2:ℝ) • (M 2 i).field + (K i).field := by
  funext x j
  have hj : e₂ i = 0 := Pi.single_eq_of_ne hi _
  simp only [center_apply,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,Velocity.rotation]
  simp only [Velocity.field,specialField,Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,radius_sub,hj]
  ring

theorem dilation_center :
    dilation = -(center p₀ D.field) + center p₀ (K 2).field := by
  rw [dilation,normal,Velocity.center_dilation,Velocity.displacement_basis]
  module

theorem translation_smooth (i : Fin 3) : ContDiff ℝ ∞ (translation i) := by
  unfold translation
  split
  · exact ((K 2).shifted_smooth e₂).neg
  exact (K i).shifted_smooth e₂

theorem translation_killing (i : Fin 3) : Killing (translation i) := by
  unfold translation
  split
  · simpa only [neg_one_smul] using!
      ((K 2).shifted_killing e₂).smul ((K 2).shifted_smooth e₂) (-1)
  exact (K i).shifted_killing e₂

theorem dilation_smooth : ContDiff ℝ ∞ dilation := D.smooth.add (K 2).smooth

theorem dilation_killing : Killing dilation :=
  D.killing.add (K 2).killing D.smooth (K 2).smooth

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Chart
end
