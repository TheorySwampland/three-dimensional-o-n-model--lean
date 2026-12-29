module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Finite.Atom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Spin
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Sample
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Mesh
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile

/-! A smooth magnetic product is a bounded local lattice observable on
each fixed mesh, with exterior support when its tests avoid the unit ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Point.Trim

open Critical Filter StatisticalMechanics Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Multiple.Expansion.Window (Block)
open QFTInfra.Foundation
open scoped Topology

variable {S : LatticeFamily} {z : Spacing → Spacing}

def sample (S : LatticeFamily) (z : Spacing → Spacing) (a : Spacing) (b : Block) : Observable :=
  fun σ => b.value (Recovery.Strong.Mesh.field S z a σ)

theorem sample_continuous (hS : IsRawField S) (a : Spacing) {b : Block} (hb : b.compact) :
    Continuous (sample S z a b) := by
  unfold sample Block.value
  refine continuous_finsetProd _ fun j _ => ?_
  change Continuous (fun σ : SpinConfiguration 2 => (z a).val * S a σ (b.tests j))
  exact continuous_const.mul (continuous_raw_compact hS a (b.tests_compact hb j))

/-- The physical image of the exterior comparison cutoff lies inside the
unit ball once the physical radius has the stated margin. -/
theorem box_radius {a : Spacing} {r : ℕ} (ha : 16 * (a.val * (r : ℝ)) < 1)
    {x : Site} (hx : x ∈ box (8 * r)) : radius (position a x) < 1 := by
  have hz : position a 0 = 0 := by funext i; simp [position]
  have hn : ‖position a x‖ ≤ a.val * ‖x‖ := by
    simpa only [hz, dist_zero_right] using dist_position_le a x 0
  have hx' := mem_box_norm.mp hx
  push_cast at hx'
  have h := Collision.Ring.radius_le_two_norm (position a x)
  exact h.trans_lt (by nlinarith only [hn, ha, mul_le_mul_of_nonneg_left hx' a.property.le])

theorem sample_dependsOn (hS : IsRawField S) {a : Spacing} {r : ℕ} {b : Block}
    (hb : b.compact) (hout : ∀ j y, y ∈ tsupport ⇑(b.f j) → 1 < radius y)
    (ha : 16 * (a.val * (r : ℝ)) < 1) :
    DependsOn (sample S z a b) (box (8 * r) : Set Site)ᶜ := by
  classical
  intro σ τ he
  unfold sample Block.value
  refine Finset.prod_congr rfl fun j _ => ?_
  let f := b.tests j
  let Y := (finite_position_support a (b.tests_compact hb j)).toFinset
  have hY (x : Site) (hx : x ∉ Y) : f (position a x) = 0 := by
    by_contra! hne
    exact hx ((finite_position_support a (b.tests_compact hb j)).mem_toFinset.mpr hne)
  have hbox (x : Site) (hx : x ∈ Y) : x ∉ box (8 * r) := by
    intro h
    have hn := (finite_position_support a (b.tests_compact hb j)).mem_toFinset.mp hx
    have hs : position a x ∉ tsupport ⇑(b.f j) :=
      fun hm => (hout j _ hm).not_gt (box_radius ha h)
    apply hn
    change b.f j (position a x) • EuclideanSpace.single (b.l j) (1 : ℝ) = 0
    rw [image_eq_zero_of_notMem_tsupport hs, zero_smul]
  change (z a).val * S a σ f = (z a).val * S a τ f
  rw [ContactGrid.raw_evaluation hS z hY, ContactGrid.raw_evaluation hS z hY]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y hy => by rw [he y (hbox y hy)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Point.Trim
