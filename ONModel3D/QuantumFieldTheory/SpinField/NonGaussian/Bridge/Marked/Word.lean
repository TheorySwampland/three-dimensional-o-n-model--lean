module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arrival.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Walk.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Trial.Moment

/-! The same spatial word carries the terminal vacuum and any reading
of the remaining radii. A constant reading gives the ordinary bridge,
with its starting vacuum and terminal stay intact. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Marked

open Filter MeasureTheory
open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Graph I E) (q : I → ℝ) (a b : I)

def cost (f : (I → ℝ) → ℝ≥0∞) (h : History I) := ENNReal.ofReal (vacuum g (h 0)) * f (h 0)

def endCost (b : I) (f : (I → ℝ) → ℝ≥0∞) : History I → ℝ≥0∞ := hold b (cost g f)

def read (f : (I → ℝ) → ℝ≥0∞) : List I → ℝ≥0∞
  | [] => 0
  | i :: w => if i = a ∧ finish i w = b then
      run g i w (endCost g b f) (initial q) / ENNReal.ofReal (vacuum g q) else 0

variable {f : (I → ℝ) → ℝ≥0∞}

omit [DecidableEq I] in
theorem measurable_cost (hf : Measurable f) : Measurable (cost g f) :=
  (((continuous_vacuum g).measurable.comp (measurable_pi_apply 0)).ennreal_ofReal).mul
    (hf.comp (measurable_pi_apply 0))

theorem measurable_endCost (hf : Measurable f) : Measurable (endCost g b f) :=
  measurable_hold b (measurable_cost g hf)

theorem measurable_read (hf : Measurable f) (w : List I) :
    Measurable fun r => read g r a b f w := by
  cases w with
  | nil => exact measurable_const
  | cons i w =>
    by_cases h : i = a ∧ finish i w = b
    · simp only [read,ite_eq_left h]
      exact ((measurable_run g i w (measurable_endCost g b hf)).comp
        (show Measurable (@initial I) from Measurable.of_eval fun _ => measurable_id)).div
          ((continuous_vacuum g).measurable.ennreal_ofReal)
    · simp only [read,ite_eq_right h]
      exact measurable_const

theorem endCost_present (b : I) (f : (I → ℝ) → ℝ≥0∞) (h k : History I) (hk : h 0 = k 0) :
    endCost g b f h = endCost g b f k := by
  simp only [endCost,hold,cost,record_zero,hk]

theorem read_one (w : List I) : read g q a b 1 w = ordinary g q a b w := by
  have he : cost g 1 = (fun h => ENNReal.ofReal (vacuum g (h 0))) := by
    funext t
    simp [cost]
  cases w <;> simp [read,endCost,he,ordinary,terminal]

theorem read_sum (hf : Measurable f) :
    (∑' w, read g q a b f w) =
      (∫⁻ h, cost g f h ∂Walk.paths g a b (initial q)) / ENNReal.ofReal (vacuum g q) := by
  rw [tsum_list,read,zero_add,Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · rw [Walk.paths_eval _ _ _ _ (measurable_cost g hf),div_eq_mul_inv,← ENNReal.tsum_mul_right]
    refine tsum_congr fun w => ?_
    by_cases h : finish a w = b
    · simp [read,h,div_eq_mul_inv,endCost]
    · simp [read,h]
  · intro i _ hi
    simp [read,hi]

theorem square {Z : (I → ℝ) → ℝ} (hz : Measurable Z) {c C : ℝ}
    (hc : 0 ≤ c) (hC : 0 ≤ C) (w : List I) :
    Trial.SquareBound c C (ordinary g q a b w)
      (read g q a b (fun r => ENNReal.ofReal (Z r)) w)
      (read g q a b (fun r => ENNReal.ofReal (Z r ^ 2)) w) := by
  rw [← read_one]
  cases w with
  | nil => simp [read,Trial.SquareBound]
  | cons i w =>
    by_cases h : i = a ∧ finish i w = b
    · have he (f : (I → ℝ) → ℝ≥0∞) (hf : Measurable f) :
          read g q a b f (i::w) = (ENNReal.ofReal (vacuum g q))⁻¹ *
            ∫⁻ t, cost g f t ∂Walk.history g b i w (initial q) := by
        rw [read,ite_eq_left h,Walk.history_eval g b i w (initial q) (measurable_cost g hf),div_eq_mul_inv,mul_comm]
        rfl
      rw [he 1 measurable_const,he _ hz.ennreal_ofReal,he _ ((hz.pow_const 2).ennreal_ofReal)]
      apply Trial.SquareBound.mul
      refine Trial.SquareBound.average (measurable_cost g (f := 1) measurable_const).aemeasurable
        (Eventually.of_forall fun t => ?_)
      simp only [cost,Pi.one_apply,mul_one]
      exact Trial.SquareBound.point hc hC _ _
    · simp [read,h,Trial.SquareBound]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Marked
end
