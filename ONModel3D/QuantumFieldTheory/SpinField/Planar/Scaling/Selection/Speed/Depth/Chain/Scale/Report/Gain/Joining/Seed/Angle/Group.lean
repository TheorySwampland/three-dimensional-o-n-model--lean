module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Redraw.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Parent

/-! Regroup whole fine cells into a single microscopic letter. Agreement
outside the modified core passes to the exact flattened record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle

open Finset StatisticalMechanics Carrier
open Stress.Fixed.Construction.Mesh.Root
open Block (width index)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine group grid child index_iff)
open scoped Classical

variable {A : Type} [Nonempty A] {m n r R d : ℕ} {x z : Word (Word A m) R}

def flat (x : Word (Word A m) R) : Word A (combine R m) := (group A R m).symm x

theorem flat_eq {j : Site} (hj : j ∈ box (combine R m))
    (he : Carrier.extend x (index 0 m j) = Carrier.extend z (index 0 m j)) :
    Carrier.extend (flat x) j = Carrier.extend (flat z) j := by
  rw [Carrier.extend,dite_eq_left hj,Carrier.extend,dite_eq_left hj]
  rw [Carrier.extend,dite_eq_left (index_iff.mpr hj),Carrier.extend,dite_eq_left (index_iff.mpr hj)] at he
  exact congrFun he (Recovery.Layer.Band.Tree.offset m j)

theorem flat_agrees (h : agrees r x z) : agrees (combine r m) (flat x) (flat z) := by
  intro j hj
  by_cases ht : j ∈ box (combine R m)
  · exact flat_eq ht (h _ fun he => hj (index_iff.mp he))
  rw [Carrier.extend,dite_eq_right ht,Carrier.extend,dite_eq_right ht]

theorem flat_local (i : Site) (a : ↥(box m))
    (h : ∀ j ∈ StatisticalMechanics.move i (box d), Carrier.extend x j = Carrier.extend z j)
    {b : ℕ} (hb : b ≤ d*width m) :
    ∀ j ∈ StatisticalMechanics.move (child m i a) (box b),
      Carrier.extend (flat x) j = Carrier.extend (flat z) j := by
  intro j hj
  by_cases ht : j ∈ box (combine R m)
  · exact flat_eq ht (h _ (Draw.parent hj (Draw.point_window m i a) hb))
  rw [Carrier.extend,dite_eq_right ht,Carrier.extend,dite_eq_right ht]

theorem grouped_sum (n m : ℕ) (F : Site → ℝ) :
    (∑ i ∈ box n, ∑ a : ↥(box m), F (child m i a)) = ∑ j ∈ box (combine n m), F j := by
  rw [← sum_coe_sort (box n),← sum_coe_sort (box (combine n m))]
  rw [← Fintype.sum_prod_type (fun z : ↥(box n) × ↥(box m) => F (child m z.1.val z.2))]
  exact Fintype.sum_equiv (grid n m) _ _ (fun _ => rfl)

def tilt (W : Site → Word A m → ℝ) (n : ℕ) (x : Word (Word A m) R) :=
  ∑ i ∈ box n, W i (Carrier.extend x i)

theorem tilt_eq (W : Site → Word A m → ℝ) (hr : r ≤ n) (hn : n ≤ R) (h : agrees r x z) :
    tilt W R x - tilt W R z = tilt W n x - tilt W n z := by
  unfold tilt
  rw [← sum_sub_distrib,← sum_sub_distrib]
  refine (sum_subset (Critical.Cut.box_subset hn) fun i _ hi => ?_).symm
  rw [h i (fun he => hi (Critical.Cut.box_subset hr he)),sub_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle
end
