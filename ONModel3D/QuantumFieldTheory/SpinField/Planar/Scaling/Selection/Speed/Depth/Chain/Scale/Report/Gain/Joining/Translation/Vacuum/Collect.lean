module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum.Cover

/-! Regroup a finite gas by connected components before transporting the surviving objects to the next scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum

open Reference Finset Logarithm
open Real (exp)
open Reference.Gas (difference)
open scoped Classical Topology

variable {I A : Type*} [CommSemiring A] {G : Gas I} {s : Finset I}
    {c : Finset (Finset I)}

theorem Pack.product (h : Pack G s c) (f : Finset I → A) (h0 : f ∅ = 1)
    (hf : ∀ u ⊆ s, ∀ v ⊆ s, G.Apart u v → f (u ∪ v) = f u * f v) :
    (∏ t ∈ c, f t) = f (cover c) := by
  induction c using Finset.induction_on with
  | empty => simp [cover,h0]
  | @insert t c ht ih =>
    have hc : Pack G s c := by
      obtain ⟨ha,hb⟩ := (blocks G).mem_families.mp h
      exact (blocks G).mem_families.mpr ⟨(subset_insert t c).trans ha,hb.mono (subset_insert ..)⟩
    have hd : G.Apart t (cover c) := by
      intro i hi j hj
      obtain ⟨v,hv,hj'⟩ := mem_biUnion.mp hj
      exact h.apart (mem_insert_self ..) (mem_insert_of_mem hv) (fun e => ht (e.symm ▸ hv))
        i hi j hj'
    have he : cover (insert t c) = t ∪ cover c := by simp only [cover,biUnion_insert,id_eq]
    rw [prod_insert ht,he,hf _ (h.piece (mem_insert_self ..)).1 _ hc.inside hd,ih hc]

theorem regroup (G : Gas I) (s : Finset I) (f : Finset I → A) (h0 : f ∅ = 1)
    (hf : ∀ u ⊆ s, ∀ v ⊆ s, G.Apart u v → f (u ∪ v) = f u * f v) :
    ∑ t ∈ s.powerset, f t = (blocks G).partition f (pieces G s) := by
  symm
  refine sum_bij (fun c _ => cover c) (fun _ hc => mem_powerset.mpr (Pack.inside hc))
    (fun _ hc _ hd he => Subset.antisymm (Pack.included hc hd he)
      (Pack.included hd hc he.symm)) ?_ (fun _ hc => Pack.product hc f h0 hf)
  intro t ht
  obtain ⟨c,hc,he⟩ := decompose G t
  exact ⟨c,hc.mono (mem_powerset.mp ht),he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum
end
