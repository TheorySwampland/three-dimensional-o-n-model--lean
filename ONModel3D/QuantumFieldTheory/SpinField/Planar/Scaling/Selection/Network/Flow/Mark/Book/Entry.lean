module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Core
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Panel

/-! The printed endpoint lists agree with direct summation over each support. Padding the two lists contributes zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book

open Speed.Depth.Radial.Magnetic.Word
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    (b : Book κ) (L : Space J →ₗ[J] J)

variable [Fintype κ]

theorem front_eq (J : Type) [CommRing J] [Algebra ℝ J] (q : Sphere) (k : κ) :
    b.front J q k = ∑ i, algebraMap ℝ J (b.ends.right k i) •
      word J ((b.ends.inner i).at b.ends.unit q) := by
  let f := fun i => algebraMap ℝ J (Ends.takeInner b.left b.right b.base b.unit k i) •
    word J ((Ends.inward b.left b.right i).at b.unit q)
  symm
  refine (Equiv.sum_comp (Fintype.equivFin (Ends.Slot b.left b.right)).symm f).trans ?_
  rw [Fintype.sum_sum_type]
  simp only [f,Ends.takeInner,Ends.inward,Sum.elim_inl,Sum.elim_inr,map_zero,zero_smul,
    Finset.sum_const_zero,add_zero]
  let g (w : Eliminate.Label b.lo b.hi) :=
    algebraMap ℝ J (b.left k w * (Pattern.direct w).stripUnit b.base b.unit) •
      word J ((Pattern.direct w).at b.unit q)
  change (∑ w : Ends.book b.left, g w.val) = ∑ w : (b.left k).support, g w.val
  rw [Finset.sum_coe_sort _ g,Finset.sum_coe_sort _ g]
  symm
  refine Finset.sum_subset (Ends.support_book b.left k) fun i _ hi => ?_
  dsimp only [g]
  rw [Finsupp.notMem_support_iff.mp hi,zero_mul,map_zero,zero_smul]

theorem rear_eq (J : Type) [CommRing J] [Algebra ℝ J] (q : Sphere) (k : κ) :
    b.rear J q k = ∑ i, algebraMap ℝ J (b.ends.left k i) •
      word J ((b.ends.outer i).at b.ends.unit q) := by
  let f := fun i => algebraMap ℝ J (Ends.takeOuter b.left b.right b.base b.unit k i) •
    word J ((Ends.outward b.left b.right i).at b.unit q)
  symm
  refine (Equiv.sum_comp (Fintype.equivFin (Ends.Slot b.left b.right)).symm f).trans ?_
  rw [Fintype.sum_sum_type]
  simp only [f,Ends.takeOuter,Ends.outward,Sum.elim_inl,Sum.elim_inr,map_zero,zero_smul,
    Finset.sum_const_zero,zero_add,rear,right_unit]
  let g (w : Mobius.Table.Outside) :=
    algebraMap ℝ J (b.right k w * (Pattern.reflectFactor w b.base *
      (Pattern.inverted w).stripUnit b.base b.unit)) • word J ((Pattern.inverted w).at b.unit q)
  change (∑ w : Ends.book b.right, g w.val) = ∑ w : (b.right k).support, g w.val
  rw [Finset.sum_coe_sort _ g,Finset.sum_coe_sort _ g]
  symm
  refine Finset.sum_subset (Ends.support_book b.right k) fun i _ hi => ?_
  dsimp only [g]
  rw [Finsupp.notMem_support_iff.mp hi,zero_mul,map_zero,zero_smul]

variable {F : Frame κ} {b}

theorem front_unit (he : F.ends = b.ends) (k : κ) :
    b.front J Frame.unit k = column F J k := by
  rw [front_eq,column]
  unfold Frame.lowWord
  rw [he]

theorem rear_unit (he : F.ends = b.ends) (k : κ) (y : Space J) :
    L (b.rear J Frame.unit k * y) = row F L k y := by
  rw [rear_eq,Finset.sum_mul,map_sum,row,LinearMap.sum_apply]
  unfold Frame.topWord
  rw [he]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc,map_smul,LinearMap.smul_apply]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book
end
