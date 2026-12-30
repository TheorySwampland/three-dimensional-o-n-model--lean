module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cap.Product
import Mathlib.Tactic.Positivity

/-! Integrable majorants for the two local variations of a
logarithmic direction after excising the poles. The free variable
is the second insertion and the integration variable is the variation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cap

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open scoped Topology

def firstBound (z q : Point 2) :=
  contactCost (chord 0 q) *
    (1 + oppositeCost (chord 0 q) + oppositeCost (chord z q) + oppositeCost (chord 0 z))

def secondBound (z q : Point 2) :=
  contactCost (chord z q) *
    (1 + oppositeCost (chord z q) + poleCost (chord 0 q) + poleCost (chord 0 z))

theorem first_nonneg (z q : Point 2) : 0 ≤ firstBound z q := by
  have h₀ := contact_nonneg 0 q
  have h₁ := opposite_nonneg 0 q
  have h₂ := opposite_nonneg z q
  have h₃ := opposite_nonneg 0 z
  unfold firstBound
  positivity

theorem second_nonneg (z q : Point 2) : 0 ≤ secondBound z q := by
  have h₀ := contact_nonneg z q
  have h₁ := opposite_nonneg z q
  have h₂ := pole_nonneg 0 q
  have h₃ := pole_nonneg 0 z
  unfold secondBound
  positivity

theorem first_integrable :
    Integrable (fun a : Point 2 × Point 2 => firstBound a.1 a.2) (area.prod area) := by
  have h₁ := same_pair.comp_snd area
  have h₂ := integrable_column opposite_measurable opposite_integrable contact_integrable
  have h₃ := opposite_integrable.mul_prod contact_integrable
  refine ((h₁.add h₂).add h₃).congr ?_
  filter_upwards with a
  simp only [Pi.add_apply, firstBound]
  rw [mul_add _ (_ + _ + _), mul_add _ (_ + _), mul_comm (oppositeCost (chord a.1 a.2)),
    mul_comm (oppositeCost (chord 0 a.1))]

theorem second_integrable :
    Integrable (fun a : Point 2 × Point 2 => secondBound a.1 a.2) (area.prod area) := by
  have hm : Measurable (fun t => contactCost t * (1 + oppositeCost t)) :=
    contact_measurable.mul (measurable_const.add opposite_measurable)
  have h₁ := integrable_chord hm same_pair
  have h₂ := integrable_column contact_measurable contact_integrable pole_integrable
  have h₃ := integrable_row contact_measurable contact_integrable pole_integrable
  refine ((h₁.add h₂).add h₃).congr ?_
  filter_upwards with a
  simp only [Pi.add_apply, secondBound, mul_add]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cap
end
