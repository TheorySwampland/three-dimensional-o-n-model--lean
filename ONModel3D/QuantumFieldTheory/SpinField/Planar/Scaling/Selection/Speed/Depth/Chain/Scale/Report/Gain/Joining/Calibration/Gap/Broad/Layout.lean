module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Slot.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Tensor

/-! Set a separate input radius for each slot. A configuration
outside one of these radii is assigned zero weight, so this
multilinear map is defined on the original graph spaces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad

open MeasureTheory Network Network.Flow
open Slot (Local ValidLocal price price_pos)
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Letter.Period.Magnetic.Placement (loss place stack valid_stack valid_empty local_place
  inside_place empty measurable_stack measurable_place price_stack place_price)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u : ℝ} {n : ℕ}

structure Layout (F : Frame κ) (u : ℝ) (n : ℕ) where
  center : Fin n → Point 2
  scale : Fin n → Spacing
  room : Fin n → ℝ
  small : ∀ i, (scale i).val ≤ 1
  period : ∀ i, ∃ p : ℤ, (scale i).val = F.period^p
  inside : ∀ i, ‖center i‖ + (scale i).val*room i ≤ u
  apart : ∀ i j, i ≠ j → (scale i).val*room i + (scale j).val*room j ≤ ‖center i-center j‖

namespace Layout

variable (L : Layout F u n) (x : Fin n → Local F u)

def allowed := ∀ i, ValidLocal F (L.room i) (x i).val

theorem measurable_allowed :
    MeasurableSet {x : Fin n → Local F u | L.allowed x} := by
  simp only [allowed,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => (measurable_subtypeVal.comp (measurable_pi_apply i))
    (Slot.measurableSet_validLocal F (L.room i))

def pieces (i : Fin n) := place (L.center i) (L.scale i) (x i).val

theorem valid (hx : L.allowed x) : ValidLocal F u (stack (L.pieces x)) := by
  apply valid_stack
  · intro i
    obtain ⟨p,hp⟩ := L.period i
    exact local_place (hx i) hp (L.inside i)
  intro i j hij
  exact (inside_place (hx i) _ _).free (inside_place (hx j) _ _) (L.apart i j hij)

def joined := if L.allowed x then stack (L.pieces x) else Letter.Period.Magnetic.Placement.empty

def assemble : Local F u := ⟨L.joined x,by
  rw [joined]
  split
  · exact L.valid _ ‹_›
  exact valid_empty F u⟩

theorem assembled (hx : L.allowed x) : (L.assemble x).val = stack (L.pieces x) :=
  ite_eq_left hx

theorem measurable_assemble : Measurable L.assemble := by
  have h : Measurable L.pieces := measurable_pi_iff.mpr fun i =>
    (measurable_place (L.center i) (L.scale i)).comp
      (measurable_subtypeVal.comp (measurable_pi_apply i))
  have hj : Measurable L.joined := Measurable.ite L.measurable_allowed
    ((measurable_stack _).comp h) measurable_const
  exact hj.subtype_mk

def ratio (η : ℝ) :=
  if L.allowed x then Slot.price F η (L.assemble x).val / ∏ i, Slot.price F η (x i).val else 0

def cost (η : ℝ) := Real.exp η * ∏ i, (L.scale i).val^(-loss F η)

theorem cost_pos (η : ℝ) : 0 < L.cost η :=
  mul_pos (Real.exp_pos _) (Finset.prod_pos fun i _ =>
    Real.rpow_pos_of_pos (L.scale i).property _)

theorem measurable_ratio (η : ℝ) : Measurable (fun x => L.ratio x η) :=
  Measurable.ite L.measurable_allowed (((Slot.measurable_price F η).comp
    (measurable_subtypeVal.comp L.measurable_assemble)).div
      (Finset.measurable_prod _ fun i _ => (Slot.measurable_price F η).comp
        (measurable_subtypeVal.comp (measurable_pi_apply i)))) measurable_const

theorem ratio_le (hA : 1 ≤ F.protect) (hu : u < 1/2) {η : ℝ} (hη : 0 ≤ η) :
    |L.ratio x η| ≤ L.cost η := by
  by_cases hx : L.allowed x
  · rw [ratio,ite_eq_left hx,abs_of_pos (div_pos (Slot.price_pos _ _ _)
      (Finset.prod_pos fun _ _ => Slot.price_pos _ _ _)),
      div_le_iff₀ (Finset.prod_pos fun i _ => Slot.price_pos F η (x i).val),cost,mul_assoc,
      ← Finset.prod_mul_distrib,L.assembled x hx]
    exact (price_stack F hη (L.pieces x)).trans (mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun _ _ => (Slot.price_pos _ _ _).le)
        (fun i _ => place_price _ _ (x i).property hA hu hη (L.small i))) (Real.exp_pos _).le)
  rw [ratio,ite_eq_right hx,abs_zero]
  exact (L.cost_pos _).le

end Layout
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad
end
