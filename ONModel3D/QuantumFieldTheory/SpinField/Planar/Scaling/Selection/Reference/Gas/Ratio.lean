module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas.Contact
import Mathlib.Tactic.Linarith

/-! Uniform deletion bounds and absence of zeros for a finite gas.
The estimate holds for real or complex activities, at every subset
of the original finite object set. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas

open Finset Real
open scoped Classical

variable {I 𝕜 : Type*} {G : Gas I} [NormedField 𝕜]
    {a : I → 𝕜} {w : I → ℝ} {s t : Finset I} {i : I}

private theorem one_step {x y : 𝕜} {u : ℝ} (h : exp u * ‖y‖ ≤ u * ‖x‖) :
    ‖x‖ ≤ exp u * ‖x+y‖ := by
  have ht := norm_sub_le (x+y) y
  rw [add_sub_cancel_right] at ht
  linarith only [h,mul_le_mul_of_nonneg_left ht (exp_pos u).le,
    mul_le_mul_of_nonneg_right (add_one_le_exp u) (norm_nonneg x)]

/-- Deleting any number of objects costs the exponential of the
sum of their individual bounds. -/
theorem Small.ratio (h : G.Small a w s) (ht : t ⊆ s) :
    ‖G.partition a t‖ ≤ exp (∑ i ∈ s \ t, w i) * ‖G.partition a s‖ := by
  induction s using Finset.strongInductionOn generalizing t with
  | _ s ih =>
    by_cases hs : s ⊆ t
    · simp [Subset.antisymm hs ht]
    obtain ⟨i,hi,he⟩ := not_subset.mp hs
    let v := s.erase i
    have hv : v ⊂ s := erase_ssubset hi
    have hn : i ∉ v := notMem_erase _ _
    have hu := h.restrict hv.1
    have ha := ih _ hv hu (G.avoid_subset v {i})
    have hb : G.Small a w (insert i v) := by rwa [show insert i v = s from insert_erase hi]
    have hc : ‖G.partition a v‖ ≤ exp (w i) * ‖G.partition a s‖ := by
      have hm := one_step (hb.change hn ha)
      rwa [← G.insert_eq _ hn, show insert i v = s from insert_erase hi] at hm
    have hd : s \ t = insert i (v \ t) := by
      ext j
      by_cases hj : j = i
      · subst j
        simp [hi,he]
      simp [v,hj]
    refine (ih _ hv hu (subset_erase.mpr ⟨ht,he⟩)).trans ?_
    rw [hd,sum_insert (fun h : i ∈ v \ t => hn (mem_sdiff.mp h).1),exp_add,
      mul_comm (exp (w i)),mul_assoc]
    exact mul_le_mul_of_nonneg_left hc (exp_pos _).le

theorem Small.lower (h : G.Small a w s) :
    1 ≤ exp (∑ i ∈ s, w i) * ‖G.partition a s‖ := by
  simpa [G.empty] using h.ratio (empty_subset _)

theorem Small.nonzero (h : G.Small a w s) : G.partition a s ≠ 0 := by
  intro he
  have hh := h.lower
  rw [he, norm_zero, mul_zero] at hh
  exact one_pos.not_ge hh

theorem Small.positive {a : I → ℝ} (h : G.Small a w s) : 0 < G.partition a s := by
  induction s using Finset.induction_on with
  | empty => rw [G.empty]; exact one_pos
  | @insert i s hi ih =>
    have hu := h.restrict (subset_insert i s)
    have hx := ih hu
    have he := h.change hi (hu.ratio (G.avoid_subset s {i}))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hx] at he
    have hb := he.trans_lt (mul_lt_mul_of_pos_right (lt_of_lt_of_le
      (lt_add_one (w i)) (add_one_le_exp _)) hx)
    have hf := (mul_lt_mul_iff_right₀ (exp_pos _)).mp hb
    rw [G.insert_eq a hi]
    linarith only [(abs_lt.mp hf).1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas
