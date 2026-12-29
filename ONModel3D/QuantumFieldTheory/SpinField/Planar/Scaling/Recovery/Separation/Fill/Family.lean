module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Definition
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-! Finite extensions by open cubes whose closed cubes stay
in the unused part of the region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Fill

open MeasureTheory Metric Set QFTInfra.Foundation

variable {W X : Set (Point 2)}

theorem open_set (hX : Patch W X) : IsOpen X := by
  obtain ⟨I,_,D,hD,_,rfl⟩ := hX.shape
  refine isOpen_iUnion fun i => ?_
  obtain ⟨c,r,_,hr⟩ := hD i
  rw [hr]
  exact isOpen_ball

theorem ae_interior (hX : Patch W X) :
    ∀ᵐ x ∂(volume : Measure (Point 2)), x ∈ closure X → x ∈ X := by
  obtain ⟨I,_,D,hD,_,rfl⟩ := hX.shape
  have he (i : I) : ∀ᵐ x ∂(volume : Measure (Point 2)), x ∈ closure (D i) → x ∈ D i := by
    obtain ⟨c,r,hr,hd⟩ := hD i
    rw [hd,closure_ball c hr.ne']
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (volume.addHaar_sphere c r)]
      with x hx h
    exact lt_of_le_of_ne (mem_closedBall.mp h) fun he => hx (mem_sphere.mpr he)
  rw [closure_iUnion_of_finite]
  filter_upwards [ae_all_iff.mpr he] with x hx h
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  exact mem_iUnion.mpr ⟨i,hx i hi⟩

theorem append (hX : Patch W X) {J : Type} [Finite J]
    (y : J → Point 2) (r : J → ℝ) (hr : ∀ j, 0 < r j)
    (hs : ∀ j, closedBall (y j) (r j) ⊆ W \ closure X)
    (hd : Pairwise (fun i j => Disjoint (closedBall (y i) (r i)) (closedBall (y j) (r j)))) :
    Patch W (X ∪ ⋃ j, ball (y j) (r j)) := by
  have he : closure (⋃ j, ball (y j) (r j)) = ⋃ j, closedBall (y j) (r j) := by
    rw [closure_iUnion_of_finite]
    exact congrArg iUnion (funext fun j => closure_ball (y j) (hr j).ne')
  refine ⟨?_,?_,?_⟩
  · rw [closure_union,he]
    exact hX.compact.union (isCompact_iUnion fun _ => isCompact_closedBall _ _)
  · rw [closure_union,he]
    exact union_subset hX.subset (iUnion_subset fun j => (hs j).trans sdiff_subset)
  obtain ⟨I,_,D,hD,hp,h⟩ := hX.shape
  have hh (i : I) (j : J) : Disjoint (closure (D i)) (closure (ball (y j) (r j))) := by
    rw [closure_ball _ (hr j).ne']
    have hi : D i ⊆ X := by rw [h]; exact subset_iUnion _ i
    exact disjoint_left.mpr fun _ hu hv => (hs j hv).2 (closure_mono hi hu)
  refine ⟨I ⊕ J,inferInstance,Sum.elim D (fun j => ball (y j) (r j)),?_,?_,?_⟩
  · rintro (i|j)
    · exact hD i
    exact ⟨_,_,hr j,rfl⟩
  · rintro (i|j) (k|l) hne
    · exact hp (fun h => hne (congrArg Sum.inl h))
    · exact hh i l
    · exact (hh k j).symm
    change Disjoint (closure (ball (y j) (r j))) (closure (ball (y l) (r l)))
    rw [closure_ball _ (hr j).ne',closure_ball _ (hr l).ne']
    exact hd (fun h => hne (congrArg Sum.inr h))
  rw [iUnion_sum,h]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Fill
end
