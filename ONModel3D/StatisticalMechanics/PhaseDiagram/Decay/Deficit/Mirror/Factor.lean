module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Sample

/-! Weighted sums over the positions of individual labels commute with the exponential
over connected components, deficit-mirror.md, L3.2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror

open Finset

open Table.Partition Table.Partition.Series

variable {L V K : Type} [DecidableEq L] [Fintype L] [Zero V] [CommRing K]
  {S T : Finset L} {U : L → Finset V} {w : L → V → K}

/-- Each coefficient only uses the positions at the labels of its index set. -/
def UsesLabels (F : (L → V) → Series L K) : Prop :=
  ∀ S x y, (∀ i ∈ S, x i = y i) → F x S = F y S

/-- Sum the coefficient with one weight per label. -/
def weighted (U : L → Finset V) (w : L → V → K) (F : (L → V) → Series L K) :
    Series L K := fun S => ∑ z ∈ sample U S, (∏ i ∈ S, w i (z i)) * F z S

variable {F G : (L → V) → Series L K}

omit [Fintype L] [Zero V] in
theorem UsesLabels.expo (hF : UsesLabels F) : UsesLabels (fun z => Table.Partition.expo (F z)) := by
  intro S x y h
  exact expo_congr fun A hA _ => hF A x y fun i hi => h i (hA hi)

theorem sum_independent (h : Disjoint S T) (hF : UsesLabels F) (hG : UsesLabels G) :
    ∑ z ∈ sample U (S ∪ T), (∏ i ∈ S ∪ T, w i (z i)) * (F z S * G z T) =
      weighted U w F S * weighted U w G T := by
  rw [sum_paste h, weighted, weighted, sum_mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have h₁ (i : L) (hi : i ∈ S) : paste S x y i = x i := ite_eq_left hi
  have h₂ (i : L) (hi : i ∈ T) : paste S x y i = y i := ite_eq_right (disjoint_right.1 h hi)
  rw [hF _ _ _ h₁, hG _ _ _ h₂, prod_union h,
    prod_congr rfl fun i hi => congrArg (w i) (h₁ i hi),
    prod_congr rfl fun i hi => congrArg (w i) (h₂ i hi), mul_mul_mul_comm]

theorem weighted_expo (hF : UsesLabels F) (U : L → Finset V) (w : L → V → K) :
    weighted U w (fun z => expo (F z)) = expo (weighted U w F) := by
  refine eq_expo (by simp [weighted, sample_empty]) fun a B ha => ?_
  rw [Series.mul_apply]
  conv_lhs => unfold weighted
  conv_lhs => simp only [expo_insert _ ha, Series.mul_apply, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S hS => ?_
  have hs := mem_powerset.1 hS
  have h₁ : a ∉ S := fun h => ha (hs h)
  have hd : Disjoint (insert a S) (B \ S) := by
    refine disjoint_left.2 fun i hi hi' => ?_
    rcases mem_insert.1 hi with rfl | hi
    · exact ha (mem_sdiff.1 hi').1
    · exact (mem_sdiff.1 hi').2 hi
  have he : insert a S ∪ (B \ S) = insert a B := by
    rw [insert_union, union_sdiff_of_subset hs]
  have h := sum_independent (U := U) (w := w) hd hF hF.expo
  rw [he] at h
  simp only [slot_apply _ h₁]
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror
end
