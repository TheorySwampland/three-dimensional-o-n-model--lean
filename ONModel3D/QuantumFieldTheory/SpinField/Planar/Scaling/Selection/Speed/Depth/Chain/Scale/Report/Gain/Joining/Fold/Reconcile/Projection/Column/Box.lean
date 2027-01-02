module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Column.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single large cube contains the centered input, the complete outer
list, and its exact lattice rotation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column

open Filter Finset Critical Network
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Survey (extentBox Index)
open Lag.Axis (list scale)
open TreeJet.Layout (budget)
open Reconcile.Cubic (turnMark)
open Real (exp)
open scoped Classical

variable {κ : Type} {F : Flow.Frame κ} {m j : ℕ} {τ : Spacing}
    {a : Group3} {w : Mobius.Table.Outside}

theorem central (m j : ℕ) : box (j^2) ⊆ box (Probe.size (budget m 1) j) := by
  apply Critical.Cut.box_subset
  have h₀ : 2 ≤ budget m 1 := by unfold budget; omega
  have h₁ : (j:ℝ) ≤ exp j := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ 2).trans (le_trans ?_ (Nat.le_ceil _))
  rw [← Real.exp_natCast_mul,Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₀) (Nat.cast_nonneg _)

theorem list_radius (hm : F.period = width m)
    (v : Signal.Mark) (hv : v ∈ list τ (scale F 0 j) (Flow.Pattern.inverted w)) :
    ‖v.1‖ ≤ (extentBox m j:ℝ) := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
  let r := scale F 0 j
  have hr : r.val = (width m:ℝ)^j := by
    change (F.period^0/F.period^j)⁻¹ = _
    rw [hm,pow_zero,one_div,inv_inv]
  have ht := Relay.Layout.point_upper 0 r ((Flow.Pattern.inverted w).point i)
  rw [sub_zero] at ht
  refine ht.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((Collision.norm_le_radius _).trans (Flow.Pattern.inverted_high w i).2.le) r.property.le)).trans ?_)
  rw [hr,extentBox,Nat.cast_mul,Nat.cast_pow]
  have h₁ : 1 ≤ (width m:ℝ)^j := one_le_pow₀ (Nat.one_le_cast.mpr (width_pos m))
  have h₂ := le_mul_of_one_le_left (zero_le_one.trans h₁) (Nat.one_le_cast.mpr (width_pos m))
  push_cast
  linarith only [h₁,h₂]

theorem rear_box (hm : F.period = width m) (hj : 1 ≤ j) :
    ∀ i : Index (list τ (scale F 0 j) (Flow.Pattern.inverted w)),
      ((list τ (scale F 0 j) (Flow.Pattern.inverted w)).get i).1 ∈ box (Probe.size (budget m 1) j) :=
  Cubic.included hj (list_radius hm)

theorem turned_box (hm : F.period = width m) (hj : 1 ≤ j) :
    let u := list τ (scale F 0 j) (Flow.Pattern.inverted w)
    ∀ i : Index (u.map (turnMark a)), ((u.map (turnMark a)).get i).1 ∈
      box (Probe.size (budget m 1) j) := by
  intro u
  refine Cubic.included hj fun v hv => ?_
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hv
  simpa only [turnMark,Cubic.site_norm] using list_radius hm r hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column
end
