module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reflection.Label

/-! The reflected labels have precisely the same allowed connected
families. Their union of occupied sites transforms by the parent reflection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reflection

open Finset Reference Translation.Vacuum Atlas Pressure.Geometry
open scoped Classical

variable {X : Type} {G : Gas X} {f : X → X} {s t : Finset X}
open Grid.Orbit (mirror)
variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A} {u : Cluster (n*b)}
variable (a : Bool → Anchor (n*b)) (hb : 0 < b)

local notation "S₁" => Draw.domain n b ha

def factors (ha : 0 ≤ A) (a : Bool → Anchor (n*b)) (hb : 0 < b) :=
  (Fusion.sets (contact n A ha) (Draw.domain n b ha) (Draw.site a hb)).filter
    (Fusion.lift (blocks (graph (close n b A ha))) Draw.payload).Allowed

theorem labels (hp : Orbit.Paired a) (ha : 0 ≤ A) :
    Preserves (touch (contact n A ha) (Draw.site a hb)) label := by
  refine ⟨label_twice,?_⟩
  rintro i j (rfl|h)
  · exact .inl rfl
  refine .inr fun he => h ?_
  rw [label_site a hp,label_site a hp] at he
  exact fun _ hx _ hy hxy => he _ (Orbit.mirror_member hx) _ (Orbit.mirror_member hy)
    ((contact_map n ha).edge _ _ hxy)

theorem image_twice (t : Finset (Cluster n)) :
    (t.image label).image label = t := by
  rw [image_image,(show Function.Involutive (label (n := n)) from label_twice).comp_self,
    image_id]

private theorem family_map {X : Type} [DecidableEq X] {p : X → X} {K H : Gas X}
    {s t : Finset X} (hk : Preserves K p) (hh : Preserves H p)
    (hs : ∀ i ∈ s, p i ∈ s) (ht : t ∈ (pieces H s).filter K.Allowed) :
    t.image p ∈ (pieces H s).filter K.Allowed := by
  obtain ⟨hu,hv⟩ := mem_filter.mp ht
  obtain ⟨ht,hc⟩ := mem_filter.mp hu
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr ?_,hh.connected hc⟩,hk.allowed hv⟩
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact hs _ (mem_powerset.mp ht hj)

private theorem closed_image {X : Type} [DecidableEq X] {p : X → X}
    {s : Finset X} (hi : Function.Involutive p) (h : ∀ i ∈ s, p i ∈ s) : s.image p = s := by
  ext x
  constructor
  · intro hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact h _ hj
  intro hx
  exact mem_image.mpr ⟨_,h _ hx,hi x⟩

set_option maxHeartbeats 480000
attribute [local irreducible] Geometry.source Draw.domain

theorem family_member (hp : Orbit.Paired a) {t : Finset (Cluster (n*b))}
    (ht : t ∈ factors ha a hb) : t.image label ∈ factors ha a hb :=
  family_map (lift_labels n b ha) (labels a hb hp ha)
    (s := Draw.domain n b ha) (fun _ hj => label_member hj) ht

theorem image_factors (hp : Orbit.Paired a) (ha : 0 ≤ A) :
    (factors ha a hb).image (fun t => t.image label) = factors ha a hb :=
  closed_image (s := factors ha a hb) (p := fun t : Finset (Cluster (n*b)) => t.image label)
    image_twice (fun _ ht => family_member a hb hp ht)

theorem image_site (hp : Orbit.Paired a) (t : Finset (Cluster (n*b))) :
    (t.image label).biUnion (Draw.site a hb) = mirror (t.biUnion (Draw.site a hb)) := by
  ext i
  rw [mem_biUnion,mirror,mem_image]
  constructor
  · rintro ⟨j,hj,hi⟩
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    rw [label_site a hp] at hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact ⟨x,mem_biUnion.mpr ⟨k,hk,hx⟩,rfl⟩
  rintro ⟨x,hx,rfl⟩
  obtain ⟨k,hk,hx⟩ := mem_biUnion.mp hx
  exact ⟨label k,mem_image_of_mem _ hk,by rw [label_site a hp]; exact Orbit.mirror_member hx⟩

theorem sum_image {R : Type} [CommRing R] [Algebra ℝ R] (hp : Orbit.Paired a)
    (f g : Cluster (n*b) → R) (L : R →ₐ[ℝ] R) (i : Finset (Cell n))
    (h : ∀ j ∈ (S₁), g (label j) = L (f j)) :
    (∑ t ∈ factors ha a hb, if t.biUnion (Draw.site a hb) = mirror i then ∏ j ∈ t, g j else 0) =
      L (∑ t ∈ factors ha a hb, if t.biUnion (Draw.site a hb) = i then ∏ j ∈ t, f j else 0) := by
  have he : Function.Involutive (fun t : Finset (Cluster (n*b)) => t.image label) := image_twice
  conv_lhs => rw [← image_factors a hb hp ha,Finset.sum_image he.injective.injOn]
  rw [map_sum]
  refine sum_congr rfl fun t ht => ?_
  rw [image_site a hb hp]
  by_cases hi : t.biUnion (Draw.site a hb) = i
  · rw [ite_eq_left (congrArg mirror hi),ite_eq_left hi,
      prod_image (Function.Involutive.injective label_twice).injOn,map_prod]
    exact prod_congr rfl fun _ hj => h _ (mem_powerset.mp (mem_filter.mp (mem_filter.mp ht).1).1 hj)
  rw [ite_eq_right (fun h' => hi ((Function.Involutive.injective Orbit.mirror_twice) h')),
    ite_eq_right hi,map_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reflection
end
