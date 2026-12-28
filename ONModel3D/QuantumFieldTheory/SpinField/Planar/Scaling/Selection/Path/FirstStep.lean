module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Factor
import Mathlib.Tactic.Positivity

/-! For one actual step the multiplier need only be controlled to
first order at the origin. Control of the full translated multiplier
is unnecessary for the quadratic speed remainder. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path

open Asymptotics Filter Finset Meet
open scoped Topology

variable {ι X E V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {l : Filter ι} {w w' : ι → ℝ} {y : ι → X} {P : V →L[ℝ] E}
    {A B : ι → FormalMultilinearSeries ℝ X (X →L[ℝ] V)}
    {f f' : ι → FormalMultilinearSeries ℝ X X}
    {p q : ι → FormalMultilinearSeries ℝ X V}

theorem first_order (hp : BoundedCoeff l p) (hs : Small l y w) (hy : y =O[l] w) :
    (fun s => jet p 1 y s - origin (p s)) =O[l] w := by
  have he (s : ι) : jet p 0 y s = origin (p s) := by
    rw [jet_eq_sum, Nat.zero_add, sum_range_one]
    exact congrArg (p s 0) (Subsingleton.elim _ _)
  have hb := hp.tail hs.displacement (show 0 ≤ 1 by decide)
  simp only [he, zero_add, pow_one] at hb
  exact hb.trans hy.norm_left

theorem Factor.first (h : Factor l w p f A) (hf : BoundedCoeff l f)
    (hs : Small l y w) (hy : y =O[l] w) (hu : (fun s => origin (f s)) =O[l] w) :
    (fun s => jet p 1 y s - origin (A s) (jet f 1 y s)) =O[l] fun s => w s ^ 2 := by
  have he : error y w 1 2 =O[l] fun s => w s ^ 2 :=
    (hy.norm_left.pow 2).add (isBigO_refl _ _)
  have hb : jet f 1 y =O[l] w := ((first_order hf hs hy).add hu).congr_left fun _ =>
    sub_add_cancel _ _
  have ha := apply_bound (first_order h.bounded hs hy) hb
  simp only [← pow_two] at ha
  refine (((h.evaluate hf hs 1 2).trans he).add ha).congr_left fun s => ?_
  rw [sub_apply, sub_add_sub_cancel]

theorem Factor.first_projected (h : Factor l w p f A) (h' : Factor l w' q f' B)
    (hf : BoundedCoeff l f) (hs : Small l y w) (hy : y =O[l] w)
    (hu : (fun s => origin (f s)) =O[l] w) (hn : ∀ᶠ s in l, 0 ≤ w' s) (hw : w' =O[l] w)
    (ht : (fun s => jet f 1 y s - origin (f' s)) =O[l] fun s => w s ^ 2)
    (ha : (fun s => P.comp (origin (A s)) - P.comp (origin (B s))) =O[l] w) :
    (fun s => P (jet p 1 y s - origin (q s))) =O[l] fun s => w s ^ 2 := by
  have hb : jet f 1 y =O[l] w := ((first_order hf hs hy).add hu).congr_left fun _ =>
    sub_add_cancel _ _
  have hB : (fun s => origin (B s)) =O[l] fun _ => (1 : ℝ) := by
    simpa only [pow_zero] using! h'.bounded.term_le 0 (fun _ => (0 : X))
  have h₁ := h.first hf hs hy hu
  have h₂ := (h'.zero hn 2).trans (hw.pow 2)
  have h₃ := apply_bound ha hb
  have h₄ := apply_bound hB ht
  simp only [← pow_two] at h₃
  simp only [one_mul] at h₄
  have h₅ := (P.isBigO_comp _ l).trans ((h₁.sub h₂).add h₄)
  refine (h₅.add h₃).congr_left fun s => ?_
  simp only [sub_apply, ContinuousLinearMap.comp_apply, map_add, map_sub]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path
