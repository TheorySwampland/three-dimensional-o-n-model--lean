module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Array.Factor

/-! Work with exactly the enlarged inner cube. The values outside
are padding and have no effect on the prescribed reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Array

open Finset Function
open scoped Classical

variable {I A : Type} [DecidableEq I] (S : Finset I) (b : A)

def pad (v : ↥S → A) (i : I) := if h : i ∈ S then v ⟨i,h⟩ else b

def pinned (w : I → A) := ∀ i, i ∉ S → w i = b

def trim (w : I → A) (i : ↥S) := w i.val

def extend (V : (↥S → A) → ℝ) (w : I → A) :=
  if pinned S b w then V (trim S w) else 0

theorem trim_pad (v : ↥S → A) : trim S (pad S b v) = v :=
  funext fun i => dite_eq_left i.property

theorem trim_update (w : I → A) (i : ↥S) (a : A) :
    trim S (update w i.val a) = update (trim S w) i a := by
  funext j
  by_cases h : j = i
  · subst j; simp [trim]
  rw [update_of_ne h,trim,update_of_ne (Subtype.val_injective.ne h)]
  rfl

theorem pinned_update (w : I → A) (i : ↥S) (a : A) :
    pinned S b (update w i.val a) ↔ pinned S b w := by
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  rw [update_of_ne (show j ≠ i.val from fun e => hj (e.symm ▸ i.property))]

variable [Fintype A] [Fintype I]

theorem sum_extend (V : (↥S → A) → ℝ) (f : (I → A) → ℝ) :
    ∑ w, extend S b V w * f w = ∑ v, V v * f (pad S b v) := by
  simp only [extend,ite_mul,zero_mul,← sum_filter]
  refine sum_bij' (fun w _ => trim S w) (fun v _ => pad S b v)
    (fun _ _ => mem_univ _) (fun _ _ => mem_filter.mpr ⟨mem_univ _,fun i hi =>
      dite_eq_right hi⟩) ?_ (fun v _ => trim_pad S b v) ?_
  · intro w hw
    have he := (mem_filter.mp hw).2
    funext i
    by_cases hi : i ∈ S
    · exact dite_eq_left hi
    exact (dite_eq_right hi).trans (he _ hi).symm
  intro w hw
  have he := (mem_filter.mp hw).2
  have hh : pad S b (trim S w) = w := by
    funext i
    by_cases hi : i ∈ S
    · exact dite_eq_left hi
    exact (dite_eq_right hi).trans (he _ hi).symm
  rw [hh]

omit [Fintype I] in
theorem extend_zero (V : (↥S → A) → ℝ) (i : ↥S)
    (hz : ∀ v, ∑ a, V (update v i a) = 0) (w : I → A) :
    ∑ a, extend S b V (update w i.val a) = 0 := by
  simp_rw [extend,pinned_update S b w i,trim_update S w i]
  by_cases h : pinned S b w
  · simp only [ite_eq_left h,hz]
  simp only [ite_eq_right h,sum_const_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Array
end
