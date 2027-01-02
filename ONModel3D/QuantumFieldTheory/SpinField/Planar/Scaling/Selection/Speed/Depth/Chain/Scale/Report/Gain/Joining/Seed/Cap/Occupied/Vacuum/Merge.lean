module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum.Fiber

/-! Regroup without a multiplicity factor and retain the exact product on separated images. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum

open Finset
open scoped Classical

variable {I J R : Type} [DecidableEq J]
    {X Y V : Finset I} {A B : Finset J} (ι : I → J)

def grouped [AddCommMonoid R] (V : Finset I) (g : Finset I → R) (A : Finset J) :=
  ∑ X ∈ splits ι V A, g X

theorem grouped_total [Fintype J] [AddCommMonoid R] (V : Finset I) (g : Finset I → R) :
    (∑ A ∈ univ.powerset, grouped ι V g A) = ∑ X ∈ V.powerset, g X := by
  rw [powerset_univ]
  exact sum_fiberwise _ (fun X : Finset I => X.image ι) _

theorem grouped_empty [AddCommMonoid R] (V : Finset I) (g : Finset I → R) :
    grouped ι V g ∅ = g ∅ := by
  rw [grouped,splits_empty,sum_singleton]

theorem grouped_product [DecidableEq I] [Semiring R] (g : Finset I → R)
    (h : Disjoint A B)
    (hg : ∀ X ⊆ V, ∀ Y ⊆ V, Disjoint X Y → g (X ∪ Y) = g X * g Y) :
    grouped ι V g (A ∪ B) = grouped ι V g A * grouped ι V g B := by
  rw [grouped,grouped,grouped,sum_mul]
  simp only [mul_sum]
  rw [← sum_product']
  symm
  refine sum_bij' (fun p _ => p.1 ∪ p.2) (fun Z _ => (portion ι Z A,portion ι Z B))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨X,Y⟩ hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    obtain ⟨hx,hx'⟩ := (splits_iff ι).mp hx
    obtain ⟨hy,hy'⟩ := (splits_iff ι).mp hy
    exact (splits_iff ι).mpr ⟨union_subset hx hy,by rw [image_union,hx',hy']⟩
  · intro Z hz
    obtain ⟨hz,he⟩ := (splits_iff ι).mp hz
    refine mem_product.mpr ⟨(splits_iff ι).mpr ⟨(filter_subset ..).trans hz,portion_image ι ?_⟩,
      (splits_iff ι).mpr ⟨(filter_subset ..).trans hz,portion_image ι ?_⟩⟩
    · rw [he]
      exact subset_union_left
    rw [he]
    exact subset_union_right
  · rintro ⟨X,Y⟩ hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    have hx' := ((splits_iff ι).mp hx).2
    have hy' := ((splits_iff ι).mp hy).2
    exact Prod.ext (first_portion ι h hx' hy') (by
      change portion ι (X ∪ Y) B = Y
      rw [union_comm]
      exact first_portion ι h.symm hy' hx')
  · exact fun _ hz => portion_union ι ((splits_iff ι).mp hz).2
  rintro ⟨X,Y⟩ hp
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  obtain ⟨hx,hx'⟩ := (splits_iff ι).mp hx
  obtain ⟨hy,hy'⟩ := (splits_iff ι).mp hy
  exact (hg X hx Y hy (split_disjoint ι h hx' hy')).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum
end
