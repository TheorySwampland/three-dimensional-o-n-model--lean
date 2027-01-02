module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Exact.Forest

/-! Charge one sign per original singleton. The subtree partition collects
these signs once regardless of the number of erased marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic.Exact

open Finset Network Diagram
open Diagram.Forest (children subtree roots)
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped Classical

variable {s : Shape} {A B : ℝ} {x : Data s}

def component (a : Group3) (x : Data s) : Branch s → ℝ
  | .inl i => a.2.sign (x.1 i).2.2
  | .inr _ => 1

theorem subtree_factor (hx : Valid A B x) (ha : 1 < A) (hb : A^2 < B)
    (i : Branch s) (f : Branch s → ℝ) :
    (∏ j ∈ subtree A B x univ i, f j) =
      f i * ∏ k ∈ children A B x univ (some i), ∏ j ∈ subtree A B x univ k, f j := by
  apply Additive.ofMul.injective
  simpa only [ofMul_mul,ofMul_prod] using
    (Forest.sum_subtree hx ha hb (D := univ) (mem_univ i) (fun j => Additive.ofMul (f j))).symm

theorem root_factor (hx : Valid A B x) (ha : 1 < A) (hb : A^2 < B) (f : Branch s → ℝ) :
    (∏ i ∈ roots A B x univ, ∏ j ∈ subtree A B x univ i, f j) = ∏ j, f j := by
  apply Additive.ofMul.injective
  simpa only [ofMul_prod] using
    Forest.sum_roots_subtree hx ha hb univ (fun j => Additive.ofMul (f j))

theorem polarity (a : Group3) (w : Flow.Family) :
    (∏ j, component a (Tree.drawing w) j) = Flow.Mark.Orbit.polarity a.2 w := by
  rw [← Flow.Mark.Orbit.polarity_draw]
  simp only [Fintype.prod_sum_type,component,prod_const_one,mul_one]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic.Exact
end
