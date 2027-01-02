module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Shift.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Initial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The final inner panel and the center both fit in the smaller
calibration cube. A one-site perturbation of an outer mark leaves
its entire prediction ring outside this region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column

open Critical Finset Network
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Relay.Layout (height mark point Zone)
open TreeJet.Layout (outer diameter)
open Survey (extentBox)
open scoped Classical

variable {m N j n₀ : ℕ} {R τ ρ r ρ₀ : Spacing} {x : Point 2}
    {v : Signal.Mark} {i : Fin 2}

def boundary (m N j : ℕ) (R r : Spacing) : Set Site :=
  ↑(outer m (j^N) (height R r) 0)

variable (h : Zone m N j 0 R ρ₀ τ r)
include h

theorem contains :
    (Relay.Layout.initial 0 j : Set Site) ⊆ boundary m N j R r :=
  Finset.coe_subset.mpr ((h.placed.initial_inside h.inserted).trans Relay.Layout.nested)

theorem larger : box (extentBox m j) ⊆ Relay.Layout.domain m j := by
  apply Critical.Cut.box_subset
  exact Nat.mul_le_mul_right _ (by have := width_pos m; have := h.large; omega :
    1+11*width m ≤ j)

theorem smaller (hr : r.val ≤ (width m:ℝ)^j) :
    boundary m N j R r ⊆ (box (extentBox m j) : Set Site) := by
  intro z hz
  have hh := h.placed.room.limit (x := z) (p := 0) hz
  rw [sub_zero] at hh
  have ha := (Relay.Layout.height_le R r).trans
    ((mul_le_of_le_one_left r.property.le (by linarith only [h.small])).trans hr)
  have ht : (width m:ℝ)^j ≤ extentBox m j := by
    rw [extentBox,Nat.cast_mul,Nat.cast_pow]
    exact le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.mpr (by omega))
  exact mem_box_norm.mpr (by linarith only [hh,ha,ht,Nat.cast_nonneg (α := ℝ) (height R r)])

theorem separate (hp : Shift.Place m j n₀ ρ v) (hr : ρ.val ≤ R.val)
    (hx : 1 < radius x) (he : v.2 = (mark 0 τ r x i).2)
    (hv : ‖point 0 r x - v.1‖ ≤ 1) :
    Disjoint (outer m j (diameter ρ v) v.1 : Set Site) (boundary m N j R r) := by
  refine Set.disjoint_left.mpr fun z hz ht => ?_
  have hl := mul_lt_mul_of_pos_left (hx.trans_le (Collision.Ring.radius_le_two_norm _)) r.property
  have ha := hp.room.limit (x := z) (p := v.1) hz
  have hd : (diameter ρ v:ℝ) ≤ R.val*r.val := by
    have hh : v.2.1 = height τ r := congrArg Prod.fst he
    refine (TreeJet.Layout.diameter_le ρ v).trans ?_
    rw [hh]
    exact mul_le_mul hr ((Relay.Layout.height_le τ r).trans
      (mul_le_of_le_one_left r.property.le h.short)) (Nat.cast_nonneg _) R.property.le
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (point 0 r x) v.1 z
  rw [norm_sub_rev v.1 z] at h₁
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (point 0 r x) z 0
  linarith only [hl,ha,hd,h₁,h₂,hv,Relay.Layout.point_lower 0 r x,
    h.placed.room.limit (x := z) (p := 0) ht,Relay.Layout.height_le R r,h.large_radius,
    mul_le_mul_of_nonneg_right h.small r.property.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column
end
