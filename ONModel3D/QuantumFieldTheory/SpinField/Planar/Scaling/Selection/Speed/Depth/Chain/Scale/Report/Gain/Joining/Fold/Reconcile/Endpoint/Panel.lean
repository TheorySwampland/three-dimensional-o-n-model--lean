module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Endpoint.Pattern

/-! Expand each endpoint on the common label set before multiplying the measured products. The reflected coefficient includes its prescribed scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Endpoint

open Network Network.Flow WordJet TreeJet Finset PowerSeries
open Critical (Spacing)
open Flow.Mark (Book)
open Relay.Restore (positions)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ Ω : Type} [Fintype κ] {b : Book κ} {F : Frame κ}

def front (E : Ends κ) (V : Point 2 → Fin 2 → Ω → Direction) (a : κ) :=
  ∑ i, C (E.right a i) • Endpoint.read V (E.inner i)

def rear (E : Ends κ) (V : Point 2 → Fin 2 → Ω → Direction) (a : κ) :=
  ∑ i, C (E.left a i) • Endpoint.read V (E.outer i)

theorem front_sum (b : Book κ) (V : Point 2 → Fin 2 → Ω → Direction) (a : κ) :
    front b.ends V a =
      ∑ w : (b.inner a).support, C (b.inner a w.val) • Endpoint.read V (Network.Flow.Pattern.direct w.val) := by
  let f := fun i => C (Ends.takeInner b.left b.right b.base b.unit a i) •
    Endpoint.read V (Ends.inward b.left b.right i)
  refine (Equiv.sum_comp (Fintype.equivFin (Ends.Slot b.left b.right)).symm f).trans ?_
  rw [Fintype.sum_sum_type]
  simp only [f,Ends.takeInner,Ends.inward,Sum.elim_inl,Sum.elim_inr,map_zero,zero_smul,
    sum_const_zero,add_zero]
  let g (w : Eliminate.Label b.lo b.hi) :=
    C (b.left a w * (Network.Flow.Pattern.direct w).stripUnit b.base b.unit) • Endpoint.read V (Network.Flow.Pattern.direct w)
  change (∑ w : Ends.book b.left, g w.val) = ∑ w : (b.left a).support, g w.val
  rw [sum_coe_sort _ g,sum_coe_sort _ g]
  symm
  refine sum_subset (Ends.support_book b.left a) fun i _ hi => ?_
  dsimp only [g]
  rw [Finsupp.notMem_support_iff.mp hi,zero_mul,map_zero,zero_smul]

theorem rear_sum (b : Book κ) (V : Point 2 → Fin 2 → Ω → Direction) (a : κ) :
    rear b.ends V a = ∑ w : (b.outer a).support,
      C (b.outer a w.val * (w.val.val.scale b.base)⁻¹) • Endpoint.read V (Network.Flow.Pattern.inverted w.val) := by
  let f := fun i => C (Ends.takeOuter b.left b.right b.base b.unit a i) •
    Endpoint.read V (Ends.outward b.left b.right i)
  refine (Equiv.sum_comp (Fintype.equivFin (Ends.Slot b.left b.right)).symm f).trans ?_
  rw [Fintype.sum_sum_type]
  simp only [f,Ends.takeOuter,Ends.outward,Sum.elim_inl,Sum.elim_inr,map_zero,zero_smul,
    sum_const_zero,zero_add,Book.right_unit]
  let g (w : Mobius.Table.Outside) :=
    C (b.right a w * (Network.Flow.Pattern.reflectFactor w b.base *
      (Network.Flow.Pattern.inverted w).stripUnit b.base b.unit)) • Endpoint.read V (Network.Flow.Pattern.inverted w)
  change (∑ w : Ends.book b.right, g w.val) = ∑ w : (b.right a).support, g w.val
  rw [sum_coe_sort _ g,sum_coe_sort _ g]
  symm
  refine sum_subset (Ends.support_book b.right a) fun i _ hi => ?_
  dsimp only [g]
  rw [Finsupp.notMem_support_iff.mp hi,zero_mul,map_zero,zero_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Endpoint
end
