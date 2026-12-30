module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Slot.Stack
import Mathlib.Tactic.Positivity

/-! Placement of a family of local diagrams into disjoint subcubes.
The product price bound also applies when different entries have
different scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Placement

open MeasureTheory Network Network.Flow
open Network.Flow.Slot (price size shrinkBy ValidLocal Local)
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Volume (unitVolume unitVolume_pos)

variable {κ : Type} {F : Frame κ} {u v η : ℝ}
    {n : ℕ}

structure Layout (F : Frame κ) (u v : ℝ) (n : ℕ) where
  center : Fin n → Point 2
  scale : Fin n → Spacing
  small : ∀ i, (scale i).val ≤ 1
  period : ∀ i, ∃ p : ℤ, (scale i).val = F.period^p
  inside : ∀ i, ‖center i‖ + (scale i).val*u ≤ v
  apart : ∀ i j, i ≠ j → (scale i).val*u + (scale j).val*u ≤ ‖center i-center j‖

namespace Layout

variable (L : Layout F u v n) (x : Fin n → Local F u)

def families (i : Fin n) := place (L.center i) (L.scale i) (x i).val

theorem valid : ValidLocal F v (stack (L.families x)) := by
  apply valid_stack
  · intro i
    obtain ⟨p,hp⟩ := L.period i
    exact local_place (x i).property hp (L.inside i)
  intro i j hij
  exact (inside_place (x i).property _ _).free (inside_place (x j).property _ _) (L.apart i j hij)

def assemble : Local F v := ⟨_,L.valid x⟩

theorem measurable_assemble : Measurable L.assemble := by
  have h : Measurable L.families := measurable_pi_iff.mpr fun i =>
    (measurable_place (L.center i) (L.scale i)).comp
      (measurable_subtypeVal.comp (measurable_pi_apply i))
  exact ((measurable_stack _).comp h).subtype_mk

def ratio (η : ℝ) :=
  price F η (L.assemble x).val / ∏ i, price F η (x i).val

def cost (η : ℝ) := Real.exp η * ∏ i, (L.scale i).val^(-loss F η)

theorem cost_pos (η : ℝ) : 0 < L.cost η :=
  mul_pos (Real.exp_pos _) (Finset.prod_pos fun i _ =>
    Real.rpow_pos_of_pos (L.scale i).property _)

theorem measurable_ratio (η : ℝ) : Measurable (fun x => L.ratio x η) :=
  ((Flow.Slot.measurable_price F η).comp
    (measurable_subtypeVal.comp L.measurable_assemble)).div
      (Finset.measurable_prod _ fun i _ => (Flow.Slot.measurable_price F η).comp
        (measurable_subtypeVal.comp (measurable_pi_apply i)))

theorem ratio_pos (η : ℝ) : 0 < L.ratio x η :=
  div_pos (Flow.Slot.price_pos _ _ _) (Finset.prod_pos fun _ _ => Flow.Slot.price_pos _ _ _)

theorem ratio_le (hA : 1 ≤ F.protect) (hu : u < 1/2) (hη : 0 ≤ η) :
    |L.ratio x η| ≤ L.cost η := by
  rw [abs_of_pos (L.ratio_pos x η),ratio,
    div_le_iff₀ (Finset.prod_pos fun i _ => Flow.Slot.price_pos F η (x i).val),cost,mul_assoc,
    ← Finset.prod_mul_distrib]
  exact (price_stack F hη (L.families x)).trans (mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ => (Flow.Slot.price_pos _ _ _).le)
      (fun i _ => place_price _ _ (x i).property hA hu hη (L.small i))) (Real.exp_pos _).le)

end Layout
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Placement
end
