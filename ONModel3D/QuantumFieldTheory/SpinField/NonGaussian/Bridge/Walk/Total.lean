module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Walk.Integral

/-! The ordinary spatial words have exactly the mass of the two-point
response, with the zero-jump word and terminal stay included. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge

open MeasureTheory
open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E)

namespace Walk

omit [Fintype I] in
theorem last_stop (b i : I) (f : (I → ℝ) → ℝ) :
    last (stop b f) i =
      if i = b then hold b (fun u => ENNReal.ofReal (f (u 0))) else 0 := by
  funext h
  by_cases he : i = b
  · subst i
    simp only [ite_true]
    unfold last lift stop
    simp
  · simp only [ite_eq_right he,Pi.zero_apply]
    unfold last lift stop
    simp [he]

omit [Fintype I] in
theorem run_stop (a b : I) (w : List I) (f : (I → ℝ) → ℝ) (h : History I) :
    run g a w (last (stop b f) (finish a w)) h =
      if finish a w = b then run g a w (hold b (fun u => ENNReal.ofReal (f (u 0)))) h
      else 0 := by
  rw [last_stop]
  split
  · rfl
  · exact run_zero g a w h

theorem series_terminal {q : I → ℝ} (hq : 0 ≤ q) (a b : I) :
    (∑' w, if finish a w = b then run g a w (terminal g b) (initial q) else 0) =
      ENNReal.ofReal (source g q a b) := by
  refine Eq.trans ?_ (stop_source g (h := initial q) hq a b)
  exact tsum_congr fun w => (run_stop g a b w (vacuum g) (initial q)).symm

end Walk

theorem ordinary_cons_sum (q : I → ℝ) (a b : I) :
    (∑' w, ordinary g q a b w) = ∑' w, ordinary g q a b (a :: w) := by
  rw [tsum_list,ordinary,zero_add,Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  intro i _ hi
  simp [ordinary,hi]

theorem ordinary_total {q : I → ℝ} (hq : 0 ≤ q) (a b : I) :
    (∑' w, ordinary g q a b w) = ENNReal.ofReal (response g q a b) := by
  rw [ordinary_cons_sum,response_eq,ENNReal.ofReal_div_of_pos (vacuum_pos g q),
    ← Walk.series_terminal g hq,div_eq_mul_inv,← ENNReal.tsum_mul_right]
  refine tsum_congr fun w => ?_
  by_cases h : finish a w = b <;> simp [ordinary,h,div_eq_mul_inv]

theorem ordinary_finite {q : I → ℝ} (hq : 0 ≤ q) (a b : I) (w : List I) :
    ordinary g q a b w ≠ ⊤ :=
  ne_top_of_le_ne_top ((ordinary_total g hq a b).trans_ne ENNReal.ofReal_ne_top)
    (le_tsum (ordinary g q a b) w)

theorem measurable_terminal (b : I) : Measurable (terminal g b) :=
  measurable_hold _ (((continuous_vacuum g).measurable.comp (measurable_pi_apply 0)).ennreal_ofReal)

theorem measurable_ordinary (a b : I) (w : List I) :
    Measurable (fun q => ordinary g q a b w) := by
  cases w with
  | nil => exact measurable_const
  | cons i w =>
    by_cases he : i = a ∧ finish i w = b
    · simp only [ordinary,ite_eq_left he]
      exact ((measurable_run g i w (measurable_terminal g b)).comp
        (show Measurable (@initial I) from Measurable.of_eval fun _ => measurable_id)).div
          ((continuous_vacuum g).measurable.ennreal_ofReal)
    · simp only [ordinary,ite_eq_right he]
      exact measurable_const

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge
end
