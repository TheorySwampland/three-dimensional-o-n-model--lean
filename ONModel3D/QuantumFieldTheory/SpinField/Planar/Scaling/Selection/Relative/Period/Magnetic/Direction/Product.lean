module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Direction.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Direction.Subset
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! The product rule for an ordered word of insertion directions.
Each subset records the derivatives falling on the argument, while
its complement records those falling on the operator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Direction

open Filter
open Network.Flow (analytic_apply)
open scoped Topology

variable {ι X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

variable (d : Direction ι X) {n m : ℕ} {f : X → Y}

theorem read_const_add (y : Y) (i : ι) (w : List ι) :
    d.read n (fun x => y + f x) (i :: w) = d.read n f (i :: w) := by
  have h : d.step n i (fun x => y + f x) = d.step n i f := by
    funext x
    rw [step,step,fderiv_const_add]
  rw [read,read,h]

theorem read_sub_const (y : Y) (i : ι) (w : List ι) :
    d.read n (fun x => f x - y) (i :: w) = d.read n f (i :: w) := by
  have h : d.step n i (fun x => f x - y) = d.step n i f := by
    funext x
    rw [step,step,fderiv_sub_const]
  rw [read,read,h]

variable [CompleteSpace Y] [CompleteSpace Z] {u : X → Y →L[ℝ] Z}

theorem read_apply (hu : AnalyticAt ℝ u (d.point n)) (hf : AnalyticAt ℝ f (d.point n))
    (w : Fin m → ι) :
    d.read n (fun x => u x (f x)) (List.ofFn w) =
      ∑ s : Finset (Fin m), d.read n u (pick w sᶜ) (d.read n f (pick w s)) := by
  induction m generalizing n u f with
  | zero =>
    have h (s : Finset (Fin 0)) : s = ∅ := Subsingleton.elim _ _
    rw [Finset.sum_eq_single_of_mem ∅ (Finset.mem_univ _)]
    · simp only [h (∅ : Finset (Fin 0))ᶜ,pick,Finset.sort_empty,List.map_nil,List.ofFn_zero,read]
    · intro s _ hs
      exact (hs (h s)).elim
  | succ m ih =>
    let t := fun j : Fin m => w j.succ
    have hl := d.pull_analytic hu
    have hr := d.pull_analytic hf
    have ha := d.step_analytic hu (w 0)
    have hb := d.step_analytic hf (w 0)
    rw [List.ofFn_succ,read,d.read_congr (d.step_apply hu hf (w 0)),sum_split]
    have he := d.read_add (analytic_apply hl hb) (analytic_apply ha hr) (List.ofFn t)
    refine he.trans ?_
    rw [ih hl hb t,ih ha hr t]
    simp only [compl_insert,compl_raise,pick_insert,pick_raise,d.read_pull hu,d.read_pull hf]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Direction
end
