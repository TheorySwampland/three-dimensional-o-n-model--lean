module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Region
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Add one cubic column to the left of an existing finite product.
The new center runs through a measurable subset of the gap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local

open MeasureTheory Network Network.Flow Set
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q v : ℝ} {n : ℕ}
    {L : Layout F u u n} {S : Set (Point 2)} {a : Spacing}

structure Gap (L : Layout F u u n) (q : ℝ) (S : Set (Point 2)) (a : Spacing) : Prop where
  active : q ≤ u
  small : a.val ≤ 1
  period : ∃ p : ℤ, a.val = F.period^p
  inside : ∀ y ∈ S, ‖y‖ + a.val*q ≤ u
  apart : ∀ y ∈ S, ∀ i, a.val*q + (L.scale i).val*q ≤ ‖y-L.center i‖
  measurable : MeasurableSet S
  finite : volume S < ⊤

def region (S : Set (Point 2)) : Measure S := Measure.comap Subtype.val volume

theorem finite_region (hs : MeasurableSet S) (he : volume S < ⊤) :
    IsFiniteMeasure (region S) := by
  refine ⟨?_⟩
  rw [region,Measure.comap_apply _ Subtype.val_injective
    (fun _ he => (MeasurableEmbedding.subtypeVal hs).measurableSet_image.mpr he) _ MeasurableSet.univ,image_univ,Subtype.range_coe]
  exact he

namespace Gap

variable (h : Gap L q S a)

def layout (y : S) : Layout F q u (n+1) where
  center := Fin.cons y.val L.center
  scale := Fin.cons a L.scale
  small := Fin.cases h.small L.small
  period := Fin.cases h.period L.period
  inside := Fin.cases (h.inside y y.property) (fun i => (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left h.active (L.scale i).property.le)).trans (L.inside i))
  apart i j he := by
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (he rfl).elim
      | succ j => exact h.apart y y.property j
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero,Fin.cons_succ]
        rw [add_comm,norm_sub_rev]
        exact h.apart y y.property i
      | succ j =>
        exact (add_le_add (mul_le_mul_of_nonneg_left h.active (L.scale i).property.le)
          (mul_le_mul_of_nonneg_left h.active (L.scale j).property.le)).trans
          (L.apart i j (fun hh => he (congrArg Fin.succ hh)))

theorem motion : Motion h.layout (Fin.cons a L.scale) := by
  refine ⟨fun _ _ => rfl,?_⟩
  intro i
  cases i using Fin.cases with
  | zero => exact measurable_subtypeVal
  | succ i => exact measurable_const

variable (η : Wide) (hA : 1 ≤ F.protect) (hq : q < 1/2)
    (V : Mass F q) (W : Fin n → Mass F q)

def family (y : S) := (h.layout y).product η hA hq (Fin.cons V W)

theorem dominated :
    Dominated (region S) (h.family η hA hq V W)
      (fun _ => tariff F (Fin.cons a L.scale) η.val * ∏ i, ‖(Fin.cons V W : Fin (n+1) → Mass F q) i‖) := by
  let := finite_region h.measurable h.finite
  exact h.motion.dominated η hA hq _

def insert : Mass F u := (a.val^3)⁻¹ • (h.dominated η hA hq V W).integral

theorem eval (t : Table.Map (Flow.Slot.Local F u)) :
    N.eval _ (h.insert η hA hq V W) t =
      ∫ y, (a.val^3)⁻¹ * N.eval _ (h.family η hA hq V W y) t ∂region S := by
  rw [insert,map_smul,_root_.smul_apply,smul_eq_mul,Dominated.eval,integral_const_mul]

theorem eval_eq (t : Table.Map (Flow.Slot.Local F u)) (f : Point 2 → ℝ)
    (he : ∀ y : S, (a.val^3)⁻¹ * N.eval _ (h.family η hA hq V W y) t = f y.val) :
    N.eval _ (h.insert η hA hq V W) t = ∫ y in S, f y := by
  rw [h.eval η hA hq,← integral_subtype_comap h.measurable]
  exact integral_congr_ae (.of_forall he)

end Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local
end
