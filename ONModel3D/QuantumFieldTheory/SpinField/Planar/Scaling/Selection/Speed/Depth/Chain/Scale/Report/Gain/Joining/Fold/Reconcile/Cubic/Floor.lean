module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Action
public import Mathlib.Algebra.Order.Floor.Ring

/-! One shared integer translation suffices for all centered positions in
a cut. The coordinate error is at most one lattice step, even for reflections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic

open Network Network.Diagram
open Recovery.Letter.Restart.Symmetry (Signed Group3 Space point_linear site)
open Magnetic.Word.Geometry (Allowed scene)
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

private theorem signed_floor (x y : ℝ) (b : Bool) :
    ‖⌊x + (if b then -y else y)⌋ - (⌊x⌋ + (if b then -⌊y⌋ else ⌊y⌋))‖ ≤ 1 := by
  rw [Int.norm_eq_abs]
  have h : |⌊x + (if b then -y else y)⌋ - (⌊x⌋ + (if b then -⌊y⌋ else ⌊y⌋))| ≤ (1:ℤ) := by
    apply abs_le.mpr
    cases b with
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      have := Int.floor_add_eq_or x y
      omega
    | true =>
      simp only [ite_true]
      have he := Int.floor_add_eq_or (x + -y) y
      rw [add_assoc,neg_add_cancel,add_zero] at he
      omega
  exact_mod_cast h

theorem rounded (r : Spacing) (g : Space) (z x : Point 2) :
    ‖Collision.cell r (z + point_linear g x) - (Collision.cell r z + site g (Collision.cell r x))‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  change ‖⌊(z i + (g⁻¹).pull Neg.neg x i) / r.val⌋ -
    (⌊z i / r.val⌋ + (g⁻¹).pull Neg.neg (Collision.cell r x) i)‖ ≤ 1
  simp only [Signed.pull,Signed.twist,Collision.cell,add_div,ite_div,neg_div]
  exact signed_floor _ _ _

namespace Motion

variable {κ : Type} {F : Flow.Frame κ} {t t' : F.Tone} {a : Group3}
    (p : Motion a (scene t) (scene t'))

def translation (r : Spacing) (F : Flow.Frame κ) (a : Group3) (t t' : F.Tone) : Site :=
  Collision.cell r (offset a F.ratio.val (scene t) (scene t'))

theorem rounded_mark (τ r : Spacing) (u : Cut.Atom (Contact.form t)) (hu : Allowed u) :
    let z := translation r F a t t'
    let x := turnMark a (Short.mark τ r F.period F.ratio.val (scene t) u)
    let y := Short.mark τ r F.period F.ratio.val (scene t') (p.atom u)
    y.2 = x.2 ∧ ‖y.1 - (z + x.1)‖ ≤ 1 := by
  simp only [Short.mark_eq τ r t u hu,Short.mark_eq τ r t' _ ((p.allowed u).mpr hu),
    p.reference,p.color,p.place,turnMark,translation]
  exact ⟨trivial,rounded r a.1 _ _⟩

end Motion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic
end
