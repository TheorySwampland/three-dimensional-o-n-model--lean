module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Signal.Code
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Signal.Program
import Mathlib.MeasureTheory.Function.Floor

/-! The rounded word has finite range on each shape. Variation of
the absolute centers does not enlarge this range. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Signal

open Critical Network Diagram Cut Magnetic.Word.Geometry
open MeasureTheory Finset
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {s : Shape} {A B : ℝ} {κ : Type} {F : Flow.Frame κ}

theorem measurable_loc (B : ℝ) (u : Atom s) : Measurable fun x : Data s => loc B x u := by
  rcases u with i | ⟨i,j,p,k⟩
  · exact ((measurable_pi_apply i).comp measurable_fst).fst
  have hi : Measurable (fun x : Data s => x.2 i) := (measurable_pi_apply i).comp measurable_snd
  exact hi.fst.add ((measurable_subtypeVal.comp hi.snd).mul_const _ |>.smul_const _)

theorem measurable_shift (B : ℝ) (s : Shape) :
    Measurable fun x : Data s => shift B x := by
  by_cases h : ∃ u : Atom s, Allowed u
  · simp only [shift,dite_eq_left h]
    exact measurable_loc _ _
  simp only [shift,dite_eq_right h]
  exact measurable_const

theorem measurable_unit (B : ℝ) (u : Atom s) : Measurable fun x : Data s => unit B x u := by
  rcases u with i | ⟨i,j,p,k⟩
  · exact measurable_subtypeVal.comp ((measurable_pi_apply i).comp measurable_fst).snd.fst
  exact (measurable_subtypeVal.comp ((measurable_pi_apply i).comp measurable_snd).snd).mul_const _

theorem measurable_color (u : Atom s) : Measurable fun x : Data s => color x u := by
  rcases u with i | ⟨i,j,p,k⟩
  · exact ((measurable_pi_apply i).comp measurable_fst).snd.snd
  exact measurable_const

theorem measurable_mark (a : Spacing) (b B : ℝ) (u : Atom s) :
    Measurable fun x : Data s => mark a b B x u := by
  have hm := (Collision.measurable_cell a).comp
    ((measurable_loc B u).sub (measurable_shift B s))
  exact ((measurable_of_countable (clip (limit a b))).comp hm).prodMk
    ((measurable_const.min ((measurable_unit B u).div_const a.val).nat_floor).prodMk
      (measurable_color u))

theorem simple_mark (a : Spacing) (b : ℝ) (u : Atom s) :
    Simple fun x : Drawing A B s => mark a b B x.val u := by
  let N := limit a b
  let E := (insert (0:Site) (box N)) ×ˢ (Iic N ×ˢ (univ : Finset (Fin 2)))
  refine Simple.of_finite ((measurable_mark a b B u).comp measurable_subtypeVal)
    (E.finite_toSet.subset ?_)
  rintro _ ⟨x,rfl⟩
  refine mem_product.mpr ⟨?_,mem_product.mpr ⟨mem_Iic.mpr (min_le_left _ _),mem_univ _⟩⟩
  simp only [mark,clip]
  split
  · exact mem_insert_of_mem ‹_›
  exact mem_insert_self _ _

theorem simple_code (a : Spacing) (b : ℝ) (w : Multiset (Atom s)) :
    Simple fun x : Drawing A B s => code a b B x.val w := by
  unfold code
  induction w.toList with
  | nil => exact Simple.const _
  | cons i w h =>
    simp only [List.map_cons]
    exact Simple.pair List.cons (simple_mark a b i) h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Signal
end
