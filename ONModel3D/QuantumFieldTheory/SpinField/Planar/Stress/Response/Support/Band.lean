module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Support.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Endpoint.TV
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation.Trim

/-! A near and a distant set of spin sites for a finite report table.
These supports control the joint signal and velocity of a marked
position under the posterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Support

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open Mesh Posterior
open Mesh.Root (Trim)


variable {I J : Type} {b : Spacing} {h w : ℝ} {p : Point 2}
    {T : Grid.Table I} {U : Grid.Table J} {e : J ↪ I} {i : I}

def inner (b : Spacing) (p : Point 2) (w : ℝ) : Finset Site :=
  patch b p (2*w)

theorem Inside.record (ht : Inside T b h) (d : Axis) (i : I) :
    DependsOn (Posterior.record T.signal T.velocity i d) (patch b (T.pos i) (8*h) : Set Site) :=
  fun _ _ he => funext fun c => Prod.ext (ht.signal i c he) (ht.velocity i d c he)

theorem patch_near (hw : 8*h ≤ w) (hi : ‖T.pos i - p‖ ≤ w) :
    patch b (T.pos i) (8*h) ⊆ inner b p w := by
  intro x hx
  have he := mem_patch.mp hx
  exact mem_patch.mpr ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (he.trans hw) hi).trans_eq (two_mul w).symm))

theorem Inside.near (ht : Inside T b h) (hw : 8*h ≤ w)
    (hi : ‖T.pos i - p‖ ≤ w) (d : Axis) :
    DependsOn (Posterior.record T.signal T.velocity i d) (inner b p w : Set Site) :=
  (ht.record d i).mono (Finset.coe_subset.mpr (patch_near hw hi))

variable [Fintype I]

def exterior (T : Grid.Table I) (b : Spacing) (h : ℝ) (p : Point 2) (w : ℝ) :
    Finset Site :=
  (Finset.univ.biUnion fun j => patch b (T.pos j) (8*h)).filter
    fun x => 40*w < ‖position b x - p‖

theorem exterior_far {x : Site} (hx : x ∈ exterior T b h p w) :
    40*w < ‖position b x - p‖ :=
  (Finset.mem_filter.mp hx).2

theorem patch_far (hp : 0 < w) (hw : 8*h ≤ w)
    (hi : 48*w ≤ ‖T.pos i - p‖) :
    patch b (T.pos i) (8*h) ⊆ exterior T b h p w := by
  intro x hx
  refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩, ?_⟩
  have he := mem_patch.mp hx
  rw [norm_sub_rev] at he
  linarith [norm_sub_le_norm_sub_add_norm_sub (T.pos i) (position b x) p]

theorem Inside.far (ht : Inside T b h) (hp : 0 < w) (hw : 8*h ≤ w)
    (hi : 48*w ≤ ‖T.pos i - p‖) (d : Axis) :
    DependsOn (Posterior.record T.signal T.velocity i d) (exterior T b h p w : Set Site) :=
  (ht.record d i).mono (Finset.coe_subset.mpr (patch_far hp hw hi))

omit [Fintype I] in
theorem excluded (he : Trim T U e (100*w)) (hp : 0 < w)
    (hi : i ∉ Set.range e) :
    48*w ≤ ‖T.pos i - U.pos U.root‖ := by
  have hd := lt_of_not_ge (mt (he.covers i) hi)
  rw [Geometry.interaction_radius, he.root, ← he.pos] at hd
  have hb : radius (T.pos i - U.pos U.root) ≤ 2 * ‖T.pos i - U.pos U.root‖ :=
    Collision.Ring.radius_le_two_norm _
  linarith

theorem Inside.excluded (ht : Inside T b h) (he : Trim T U e (100*w))
    (hp : 0 < w) (hw : 8*h ≤ w) (hi : i ∉ Set.range e) (c : Fin 2) :
    DependsOn (T.signal (i,c)) (exterior T b h (U.pos U.root) w : Set Site) :=
  (ht.signal i c).mono (Finset.coe_subset.mpr
    (patch_far hp hw (Support.excluded he hp hi)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Support
end
