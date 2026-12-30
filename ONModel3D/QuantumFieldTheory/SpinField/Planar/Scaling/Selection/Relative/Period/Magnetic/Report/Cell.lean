module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Slot.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Stair.Coordinate
import Mathlib.Tactic.Linarith

/-! The boxes in a channel fit into the cell and are disjoint.
A site using a nonzero depth has extra room around its box for
testing the replacement identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Report

open Network Network.Flow
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Packing (Grid gap nearest nearest_le nearest_le_one grid_lower)

variable {κ : Type} {F : Frame κ} {m : ℕ}
open Recovery.Layer.Match

def center (i : Grid m) := Stair.point m i.val

theorem center_gap (i j : Grid m) : ‖center i - center j‖ = gap m i j := by
  rw [center,center,Stair.point,Stair.point,← smul_sub,← map_sub]
  exact Stair.norm_point _ _

def zone (m : ℕ) (r : ℝ) := Finset.univ.filter fun i : Grid m => ‖center i‖ ≤ r

theorem zone_iff {r : ℝ} (hr : 0 ≤ r) (i : Grid m) :
    i ∈ zone m r ↔ ∀ j, |((i.val j : ℤ) : ℝ)| ≤ r * width m := by
  simp only [zone,Finset.mem_filter,Finset.mem_univ,true_and,center,Stair.norm_point,
    div_le_iff₀ (mesh_pos m),pi_norm_le_iff_of_nonneg (mul_nonneg hr (mesh_pos m).le),
    Int.norm_eq_abs]

variable (s : Finset (Grid m))

def site (i : Fin s.card) := (s.equivFin.symm i).val

theorem site_mem (i : Fin s.card) : site s i ∈ s := (s.equivFin.symm i).property

theorem site_inj : Function.Injective (site s) :=
  Subtype.val_injective.comp s.equivFin.symm.injective

theorem prod_site {X : Type} [CommMonoid X] (f : Grid m → X) :
    ∏ i, f (site s i) = ∏ i ∈ s, f i :=
  (Fintype.prod_equiv s.equivFin.symm _ (fun j : s => f j) fun _ => rfl).trans
    (Finset.prod_coe_sort s f)

structure Region (D : Grading F m) (u v r R : ℝ) : Prop where
  nonneg : 0 ≤ u
  small : u < 1/2
  margin : u ≤ R
  side : R * D.fraction + u ≤ 1
  edge : r + R * D.fraction ≤ v

namespace Region

variable {D : Grading F m} {u v r R : ℝ}
    (h : Region D u v r R) (hs : s ⊆ zone m r) (grow : Fin s.card → Bool)

def scale (D : Grading F m) (i : Fin s.card) := tile F m (D.select s (site s i) (grow i))

theorem scale_gap (D : Grading F m) {i j : Fin s.card} (hij : i ≠ j) :
    (scale s grow D i).val ≤ ‖center (site s i) - center (site s j)‖ := by
  rw [center_gap]
  exact (D.select_le s _ _).trans (nearest_le _ _ _ (site_mem s j)
    ((site_inj s).ne hij.symm))

include h hs in
theorem boundary (i : Fin s.card) :
    ‖center (site s i)‖ + (scale s grow D i).val * R ≤ v := by
  rw [mul_comm]
  exact (add_le_add (Finset.mem_filter.mp (hs (site_mem s i))).2
    (mul_le_mul_of_nonneg_left (D.select_small s _ _) (h.nonneg.trans h.margin))).trans h.edge

def layout : Placement.Layout F u v s.card where
  center i := center (site s i)
  scale := scale s grow D
  small i := (D.select_small _ _ _).trans D.small
  period i := D.tuned _
  inside i := (add_le_add le_rfl (mul_le_mul_of_nonneg_left h.margin
    (scale s grow D i).property.le)).trans (h.boundary s hs grow i)
  apart i j hij := by
    have hi := scale_gap s grow D hij
    have hj := scale_gap s grow D hij.symm
    rw [norm_sub_rev] at hj
    refine (add_le_add (mul_le_mul_of_nonneg_right hi h.nonneg)
      (mul_le_mul_of_nonneg_right hj h.nonneg)).trans ?_
    rw [← mul_add]
    exact mul_le_of_le_one_right (norm_nonneg _) (by linarith [h.small])

include h in
theorem clearance {i j : Fin s.card} (hij : i ≠ j)
    (hn : D.select s (site s i) (grow i) ≠ 0) :
    R * (scale s grow D i).val + (scale s grow D j).val * u ≤
      ‖center (site s i) - center (site s j)‖ := by
  have he : D.select s (site s i) (grow i) = D.depth s (site s i) := by
    cases hg : grow i <;> simp_all [Grading.select]
  have hi := D.enlarged s _ he hn
  have hj := scale_gap s grow D hij.symm
  rw [norm_sub_rev] at hj
  have hg : nearest (gap m) s (site s i) ≤ ‖center (site s i) - center (site s j)‖ := by
    rw [center_gap]
    exact nearest_le _ _ _ (site_mem s j) ((site_inj s).ne hij.symm)
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (hi.trans (mul_le_mul_of_nonneg_left hg D.positive.le)) (h.nonneg.trans h.margin))
      (mul_le_mul_of_nonneg_right hj h.nonneg)).trans ?_
  rw [← mul_assoc,mul_comm _ u,← add_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) h.side

end Region
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Report
end
