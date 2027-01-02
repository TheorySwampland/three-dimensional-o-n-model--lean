module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reflection.Atom

/-! Reflection of child cells transports the whole region of each atom.
This includes scalar corrections whose visible physical support is empty. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reflection

open Finset Reference Translation.Vacuum Atlas Pressure.Geometry
open scoped Classical

variable {X : Type} {G : Gas X} {f : X → X} {s t : Finset X}
open Grid.Orbit (mirror)
variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A} {u : Cluster (n*b)}
theorem distance (n : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    Preserves (grid n r hr) Cell.mirror := by
  refine ⟨Cell.mirror_mirror,fun x y h => ?_⟩
  change dist x.mirror.center y.mirror.center ≤ r
  rw [Cell.center_mirror,Cell.center_mirror,flip_dist]
  exact h

theorem contact_map (n : ℕ) (ha : 0 ≤ A) : Preserves (contact n A ha) Cell.mirror :=
  distance n _ _

theorem coarse_map (n b : ℕ) (ha : 0 ≤ A) :
    Preserves (close n b A ha) Cell.mirror := distance (n*b) _ _

def moved (u : Cluster n) := u.image (atom mirror)

theorem object_twice (n : ℕ) : Function.Involutive (atom (mirror (n := n))) :=
  (contact_map n (le_refl 0)).bundles.atom_twice

theorem moved_twice (u : Cluster n) : moved (moved u) = u := by
  rw [moved,moved,image_image,(object_twice n).comp_self,image_id]

private theorem scalar_mem {X : Type} {t : Finset (Finset X)} {i : X} :
    i ∈ regionOf (.inr t) ↔ ∃ j ∈ t, i ∈ j := mem_biUnion

theorem region_map (i : Object (Cell n)) : regionOf (atom mirror i) = mirror (regionOf i) := by
  cases i with
  | inl i => rfl
  | inr t =>
    change regionOf (.inr (t.image mirror)) = mirror (regionOf (.inr t))
    ext y
    rw [scalar_mem,mirror,mem_image]
    constructor
    · rintro ⟨j,hj,hy⟩
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      exact ⟨i,scalar_mem.mpr ⟨_,hs,hi⟩,rfl⟩
    rintro ⟨i,hi,rfl⟩
    obtain ⟨s,hs,hx⟩ := scalar_mem.mp hi
    exact ⟨mirror s,mem_image_of_mem _ hs,Orbit.mirror_member hx⟩

theorem objects (H : Gas (Cell n)) (hh : Preserves H Cell.mirror) :
    Preserves (graph H) (atom mirror) := by
  refine ⟨object_twice n,fun i j hij => ?_⟩
  change (regionOf _).Nonempty → (regionOf _).Nonempty → ¬ H.Apart (regionOf _) (regionOf _)
  rw [region_map,region_map]
  intro hi hj ha'
  have ne {u : Finset (Cell n)} (h : (mirror u).Nonempty) : u.Nonempty :=
    by simpa only [Orbit.mirror_twice] using Orbit.mirror_nonempty h
  exact hij (ne hi) (ne hj) fun x hx y hy he =>
    ha' _ (Orbit.mirror_member hx) _ (Orbit.mirror_member hy) (hh.edge x y he)

theorem active_fixed (n : ℕ) (ha : 0 ≤ A) :
    (active n A ha).image mirror = active n A ha := by
  ext t
  constructor
  · intro ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    exact Orbit.mirror_live hj
  intro ht
  exact mem_image.mpr ⟨_,Orbit.mirror_live ht,Orbit.mirror_twice t⟩

theorem domain (hu : u ∈ source n b A ha) : moved u ∈ source n b A ha := by
  have hm := (objects _ (coarse_map n b ha)).piece hu
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_,(mem_filter.mp hm).2⟩
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  have h := (contact_map (n*b) ha).bundles.on_atoms
    (s := active (n*b) A ha) (mem_powerset.mp (mem_filter.mp hu).1 hi)
  erw [active_fixed] at h
  exact h

theorem admissible (h : admitted (blocks (contact (n*b) A ha)) (active (n*b) A ha) u) :
    admitted (blocks (contact (n*b) A ha)) (active (n*b) A ha) (moved u) := by
  have hm := (contact_map (n*b) ha).bundles.admissible h
  erw [active_fixed] at hm
  refine (congrArg (admitted (blocks (contact (n*b) A ha)) (active (n*b) A ha)) ?_).mp hm
  exact congrArg₂ (fun d e => @Finset.image _ _ d (@atom _ e mirror) u)
    (Subsingleton.elim _ _) (Subsingleton.elim _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reflection
end
