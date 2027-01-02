module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Axis.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Entry

/-! The original rear support and the padded finite endpoint list give exactly the same signed observable for every measured list of marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Axis

open Finset Network Critical Reference
open Network.Flow.Mark (Book)
open Relay
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {κ : Type} (F : Flow.Frame κ)

variable [Fintype κ] (b : Book κ)

def weight (c : κ) (w : (b.outer c).support) :=
  b.outer c w.val * (w.val.val.scale b.base)⁻¹

def rear (c : κ) (v : Spacing) (p : List Signal.Mark → ℝ) :=
  ∑ w : (b.outer c).support, weight b c w *
    p (list b.unit v (Flow.Pattern.inverted w.val))

theorem from_book (p : Flow.Pattern → ℝ) (c : κ) :
    (∑ i, b.ends.left c i * p (b.ends.outer i)) =
      ∑ w : (b.outer c).support, weight b c w * p (Flow.Pattern.inverted w.val) := by
  let f := fun i => Flow.Ends.takeOuter b.left b.right b.base b.unit c i *
    p (Flow.Ends.outward b.left b.right i)
  refine (Equiv.sum_comp (Fintype.equivFin (Flow.Ends.Slot b.left b.right)).symm f).trans ?_
  rw [Fintype.sum_sum_type]
  simp only [f,Flow.Ends.takeOuter,Flow.Ends.outward,Sum.elim_inl,Sum.elim_inr,zero_mul,
    sum_const_zero,zero_add,weight,Flow.Mark.Book.right_unit]
  let g (w : Mobius.Table.Outside) :=
    b.right c w * (Flow.Pattern.reflectFactor w b.base *
      (Flow.Pattern.inverted w).stripUnit b.base b.unit) * p (Flow.Pattern.inverted w)
  change (∑ w : Flow.Ends.book b.right, g w.val) = ∑ w : (b.right c).support, g w.val
  rw [Finset.sum_coe_sort _ g,Finset.sum_coe_sort _ g]
  symm
  refine Finset.sum_subset (Flow.Ends.support_book b.right c) fun i _ hi => ?_
  dsimp only [g]
  rw [Finsupp.notMem_support_iff.mp hi,zero_mul,zero_mul]

theorem rear_eq (he : F.ends = b.ends) (c : κ) (i j : ℕ) (p : List Signal.Mark → ℝ) :
    (∑ a, F.ends.left c a * p (marks F i j a)) = rear b c (scale F i j) p := by
  let g := fun (τ : Spacing) a => p (list τ (scale F i j) a)
  have h : (∑ a, F.ends.left c a * p (marks F i j a)) =
      ∑ a, F.ends.left c a * g F.ends.unit (F.ends.outer a) := by
    exact sum_congr rfl fun a _ => congrArg (fun s => F.ends.left c a * p s)
      (measured F i j a).symm
  rw [h,he]
  exact from_book b (g b.ends.unit) c

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Axis
end
