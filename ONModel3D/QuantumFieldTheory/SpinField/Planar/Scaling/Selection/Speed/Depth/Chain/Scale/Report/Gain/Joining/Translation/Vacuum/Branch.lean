module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum.Delete
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Partition.Regroup

/-! Split a marked gas by the occupied components reaching its roots. The other components are unrestricted outside the new exclusion region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum

open Reference Finset Logarithm
open Real (exp)
open Reference.Gas (difference)
open scoped Classical Topology

open Shield.Frontier.Letter (Attached)
open Joining.Precision.Partition (free)

variable {I : Type} {A : Type*} [CommRing A] {H : Gas I} {E : I → Finset I} {S R : Finset I}

theorem free_apart (he : ∀ i ∈ S, ∀ j ∈ S, H.clash i j → j ∈ E i)
    {V W : Finset I} (hv : V ⊆ S) (hw : W ⊆ free E R S V) : H.Apart V W := by
  intro i hi j hj ha
  obtain ⟨hb,_,_,hc⟩ := mem_filter.mp (hw hj)
  exact hc i hi (he i (hv hi) j hb ha)

theorem branch (G : Gas I) (S R : Finset I) (E : I → Finset I)
    (he : ∀ i ∈ S, ∀ j ∈ S, G.clash i j → j ∈ E i)
    {f g : Finset I → A} (hf : f ∅ = 1)
    (hm : ∀ u v, G.Apart u v → f (u ∪ v) = f u * f v)
    (hg : ∀ u v, G.Apart u v → g (u ∪ v) = g u * g v)
    (hl : ∀ W ⊆ S, Disjoint W R → g W = f W) :
    (∑ T ∈ S.powerset, g T) =
      ∑ V ∈ S.powerset with Attached E R V,
        g V * (blocks G).partition f (pieces G (free E R S V)) := by
  rw [Joining.Precision.Partition.regroup E R S]
  refine sum_congr rfl fun V hv => ?_
  rw [← Vacuum.regroup G _ f hf (fun u _ v _ => hm u v),mul_sum]
  refine sum_congr rfl fun W hw => ?_
  have hs := mem_powerset.mp hw
  have hd := free_apart he (mem_powerset.mp (mem_filter.mp hv).1) hs
  have hu : Disjoint W R := disjoint_left.mpr fun _ hi => (mem_filter.mp (hs hi)).2.1
  rw [hg _ _ hd,hl W (hs.trans (filter_subset _ _)) hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum
end
