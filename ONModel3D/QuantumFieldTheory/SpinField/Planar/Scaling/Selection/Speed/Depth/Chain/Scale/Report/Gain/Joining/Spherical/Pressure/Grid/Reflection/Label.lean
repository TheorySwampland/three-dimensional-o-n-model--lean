module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reflection.Region

/-! A label reflects its underlying child component and swaps its placement.
This is an involution on all labels, including those outside the active set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reflection

open Finset Reference Translation.Vacuum Atlas Pressure.Geometry
open scoped Classical

variable {X : Type} {G : Gas X} {f : X → X} {s t : Finset X}
open Grid.Orbit (mirror)
variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A} {u : Cluster (n*b)}
def code (e : Bool) (t : Cluster n) : Cluster n := if e then Draw.stamp t else t

theorem code_eq (t : Cluster n) : code (Draw.side t) (Draw.payload t) = t := by
  unfold code Draw.side Draw.payload Draw.stamp
  by_cases h : Draw.mark n ∈ t
  · rw [decide_eq_true h,ite_eq_left rfl,insert_erase h]
  rw [decide_eq_false h,ite_eq_right Bool.false_ne_true,erase_eq_of_notMem h]

theorem clean (t : Cluster n) : Draw.mark n ∉ moved (Draw.payload t) := by
  intro h
  obtain ⟨j,hj,he⟩ := mem_image.mp h
  have hm : atom mirror (Draw.mark n) = Draw.mark n := by
    change Sum.inl (mirror (∅ : Finset (Cell n))) = _
    rw [mirror,image_empty]
    rfl
  exact (mem_erase.mp hj).1 ((object_twice n).injective (he.trans hm.symm))

def label (t : Cluster n) := code (!(Draw.side t)) (moved (Draw.payload t))

theorem payload (t : Cluster n) : Draw.payload (label t) = moved (Draw.payload t) := by
  rw [label,code]
  split
  · exact erase_insert (clean t)
  exact erase_eq_of_notMem (clean t)

theorem side (t : Cluster n) : Draw.side (label t) = !(Draw.side t) := by
  rw [label,code]
  cases Draw.side t
  · exact Draw.stamp_side _
  exact decide_eq_false (clean t)

theorem label_twice (t : Cluster n) : label (label t) = t := by
  change code (!(Draw.side (label t))) (moved (Draw.payload (label t))) = t
  rw [side,payload,moved_twice,Bool.not_not,code_eq]

theorem label_member {j : Cluster (n*b)} (hj : j ∈ Draw.domain n b ha) :
    label j ∈ Draw.domain n b ha := by
  rw [Draw.member,payload]
  exact domain (Draw.member.mp hj)

theorem label_site (a : Bool → Anchor (n*b)) (hp : Orbit.Paired a) (hb : 0 < b)
    (j : Cluster (n*b)) : Draw.site a hb (label j) = mirror (Draw.site a hb j) := by
  rw [Draw.site,Draw.site,side,payload,seat_moved a hp]

theorem lift_labels (n b : ℕ) (ha : 0 ≤ A) :
    Preserves (Fusion.lift (blocks (graph (close n b A ha))) Draw.payload) label := by
  refine ⟨label_twice,fun i j h => ?_⟩
  change (blocks _).clash (Draw.payload (label i)) (Draw.payload (label j))
  rw [payload,payload]
  exact (objects _ (coarse_map n b ha)).bundles.edge _ _ h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reflection
end
