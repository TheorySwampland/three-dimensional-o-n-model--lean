module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift.Letters
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum.Collect

/-! Group the changed input cells by their connected components.
Every untouched site still carries its original letter. This works
at each fixed value of an external field or before any pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift

open Finset Reference
open Translation.Vacuum (Pack cover blocks pieces)
open scoped Classical

variable {X A B : Type*} [CommRing A] (G : Gas X) (s : Finset X)

theorem initial_supports : Supports (blocks G) (pieces G s) id s := by
  constructor
  · exact fun _ hi => mem_powerset.mp (mem_filter.mp hi).1
  · exact fun _ _ _ _ hn => Or.inr fun ha => hn ha.disjoint

theorem initial (w p : X → A) :
    (∏ i ∈ s, w i) =
      ∑ t ∈ (blocks G).families (pieces G s), term id s p (fun v => ∏ i ∈ v, (w i - p i)) t := by
  have h₀ : (∏ i ∈ s, w i) = ∑ t ∈ s.powerset,
      (∏ i ∈ t, (w i - p i)) * ∏ i ∈ s \ t, p i := by
    simpa only [sub_add_cancel] using prod_add (fun i => w i - p i) p s
  rw [h₀]
  symm
  refine sum_bij (fun t _ => cover t)
    (fun _ ht => mem_powerset.mpr (Pack.inside ht))
    (fun _ ht _ hu he => Subset.antisymm (Pack.included ht hu he)
      (Pack.included hu ht he.symm)) ?_ ?_
  · intro t ht
    obtain ⟨c,hc,he⟩ := Translation.Vacuum.decompose G t
    exact ⟨c,hc.mono (mem_powerset.mp ht),he⟩
  · intro t ht
    have hd : (t : Set (Finset X)).PairwiseDisjoint id :=
      fun _ hu _ hv hne => (Pack.apart ht hu hv hne).disjoint
    rw [term,cover,prod_biUnion hd]
    rfl

def grouped (w p : X → B → A) (v : Finset X) (y : ↥v → B) :=
  ∏ i, (w i.val (y i) - p i.val (y i))

theorem initial_letters (w p : X → B → A) (x : X → B) :
    (∏ i ∈ s, w i (x i)) =
      ∑ t ∈ (blocks G).families (pieces G s), letters id s p (grouped w p) t x := by
  rw [initial G s _ (fun i => p i (x i))]
  refine sum_congr rfl fun t _ => ?_
  rw [letters,Pi.mul_apply,Finset.prod_apply,term]
  refine congrArg (· * _) (prod_congr rfl fun i _ => ?_)
  exact (prod_attach i (fun j => w j (x j) - p j (x j))).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift
end
