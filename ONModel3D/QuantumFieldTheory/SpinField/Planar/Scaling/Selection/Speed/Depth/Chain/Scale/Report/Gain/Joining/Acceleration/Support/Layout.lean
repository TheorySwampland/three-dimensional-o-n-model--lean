module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Carrier
import Mathlib.Tactic.Linarith

/-! The registration of every input cell is fixed before
looking at its graph. Separation is only required between
different input supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support

open Filter
open scoped Topology


open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Network.Flow.Slot (price price_pos Mass Local ValidLocal)
open Letter.Period.Magnetic (N)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v r s : ℝ} {X Y : Finset Site} {n : ℕ}

open Critical (Spacing)
open Network.Flow.Slot (shrinkBy size)
open Letter.Period.Magnetic.Placement (place shift translate)
open Network.Volume (unitVolume)

open Letter.Period.Magnetic.Placement (empty stack free_stack price_stack measurable_stack
  legal_place tuned_place center_shift last_shift measurable_place)
variable {Z : Finset Site} {P : Fin n → Finset Site}

structure Layout (F : Frame κ) (u v r s : ℝ) (X : Fin n → Finset Site) (Y : Finset Site) where
  center : Fin n → Point 2
  scale : Fin n → Spacing
  small : ∀ i, (scale i).val ≤ 1
  period : ∀ i, ∃ p : ℤ, (scale i).val = F.period^p
  inside : ∀ i, ∀ x ∈ X i, ∃ y ∈ Y,
    ‖(scale i).val • (r • embed x) + center i - s • embed y‖ + (scale i).val*u ≤ v
  apart : ∀ i j, i ≠ j → ∀ x ∈ X i, ∀ y ∈ X j,
    (scale i).val*u + (scale j).val*u ≤
      ‖((scale i).val • (r • embed x) + center i) -
        ((scale j).val • (r • embed y) + center j)‖

namespace Layout

variable (L : Layout F u v r s P Y) (w : ∀ i, Fiber F u r (P i))

def family (i : Fin n) := Letter.Period.Magnetic.Placement.place (L.center i) (L.scale i) (w i).val

def atSite (i : Fin n) (x : Site) := (L.scale i).val • (r • embed x) + L.center i

theorem leg (i : Fin n) (a : Fin (L.family w i).1) :
    ∃ x ∈ P i, ‖((L.family w i).2 a).center - L.atSite i x‖ +
      F.protect * ((L.family w i).2 a).last F.ratio.val < (L.scale i).val*u := by
  let t := (w i).val.2 a
  obtain ⟨x,hx,he⟩ := (w i).property.2.2 a
  refine ⟨x,hx,?_⟩
  change ‖(Letter.Period.Magnetic.Placement.shift (L.center i) (Item.scale (L.scale i) t)).center - L.atSite i x‖ +
    F.protect * (Letter.Period.Magnetic.Placement.shift (L.center i) (Item.scale (L.scale i) t)).last F.ratio.val < _
  rw [atSite,center_shift,last_shift,add_sub_add_right_eq_sub,Item.center_scale,Item.last_scale,
    ← smul_sub,norm_smul_of_nonneg (L.scale i).property.le,mul_left_comm F.protect,← mul_add]
  exact mul_lt_mul_of_pos_left he (L.scale i).property

theorem supported (i : Fin n) : Carrier F v s Y (L.family w i) := by
  obtain ⟨_,hp⟩ := L.period i
  refine ⟨legal_place _ _ (w i).property.1,tuned_place _ _ hp (w i).property.2.1,fun a => ?_⟩
  obtain ⟨x,hx,he⟩ := L.leg w i a
  obtain ⟨y,hy,hh⟩ := L.inside i x hx
  refine ⟨y,hy,?_⟩
  have ht := dist_triangle ((L.family w i).2 a).center (L.atSite i x) (s • embed y)
  simp only [dist_eq_norm] at ht
  change ‖L.atSite i x - s • embed y‖ + _ ≤ _ at hh
  linarith only [he,ht,hh]

theorem separate : Pairwise fun i j =>
    FreePair F.protect F.ratio.val (L.family w i) (L.family w j) := by
  intro i j hij a b
  obtain ⟨x,hx,he⟩ := L.leg w i a
  obtain ⟨y,hy,hf⟩ := L.leg w j b
  have hh : (L.scale i).val*u + (L.scale j).val*u ≤ ‖L.atSite i x - L.atSite j y‖ :=
    L.apart i j hij x hx y hy
  let c := ((L.family w i).2 a).center
  let d := ((L.family w j).2 b).center
  have ht := (dist_triangle (L.atSite i x) c (L.atSite j y)).trans
    (add_le_add_right (dist_triangle c d (L.atSite j y)) _)
  rw [dist_comm (L.atSite i x) c] at ht
  simp only [dist_eq_norm,c,d] at ht
  left
  unfold Apart
  exact lt_of_lt_of_le (by linarith only [he,hf,ht,hh])
    (Current.Multiple.norm_le_radius _)

end Layout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support
end
