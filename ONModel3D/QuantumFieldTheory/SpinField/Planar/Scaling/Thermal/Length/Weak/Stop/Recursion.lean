module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Stop.Stay

/-! All ordinary continuations have an exact first-stay recursion.
The terminal term includes a last stay even if the current vertex is
already one of the possible endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open MeasureTheory NonGaussian NonGaussian.Bridge
open scoped ENNReal

namespace Stop

variable {I E D : Type} [Fintype I] [Fintype E] [DecidableEq I] (G : Bridge.Graph I E)
    (T : Finset D) (P : D → I) (a : I) (r : I → ℝ) {F : (I → ℝ) → ℝ≥0∞}

def finishAt (F : (I → ℝ) → ℝ≥0∞) (r : I → ℝ) := ∑ v ∈ T, if a = P v then F r else 0

omit [Fintype I] in
theorem measurable_finish (hf : Measurable F) : Measurable (finishAt T P a F) := by
  refine Finset.measurable_sum _ fun v _ => ?_
  by_cases h : a = P v
  · simpa only [ite_eq_left h] using hf
  · simp only [ite_eq_right h]
    exact measurable_const

theorem measurable_move {H : I → (I → ℝ) → ℝ≥0∞} (hh : ∀ j, Measurable (H j)) :
    Measurable (move G a H) := Finset.measurable_sum _ fun j _ => (hh j).const_mul _

def step (F : (I → ℝ) → ℝ≥0∞) (s : I → ℝ) :=
  finishAt T P a F s + move G a (flow G T P F) s

theorem measurable_step (hf : Measurable F) : Measurable (step G T P a F) :=
  (measurable_finish T P a hf).add (measurable_move G a (measurable_flow G T P hf))

private theorem last (b : I) (F : (I → ℝ) → ℝ≥0∞) :
    Marked.read G r a b F [a] * Z G r =
      stay G a r (fun s => if a = b then F s else 0) := by
  by_cases h : a = b
  · subst b
    rw [Marked.read,ite_eq_left (by simp),← show Z G r = ENNReal.ofReal (vacuum G r) from rfl,
      ENNReal.div_mul_cancel (Z_pos G r).ne' (Z_finite G r)]
    change (∫⁻ t in Set.Ioo 0 (r a), Z G (Function.update r a t) * F (Function.update r a t)) = _
    simp only [stay,ite_true,mul_comm]
  · simp [Marked.read,h,stay]

private theorem split (hf : Measurable F) :
    flow G T P F a r =
      (∑ v ∈ T, Marked.read G r a (P v) F [a]) + nextStep G a r (flow G T P F) := by
  have h (v : D) : Marked.total G r a (P v) F =
      Marked.read G r a (P v) F [a] +
        ∑ j, arrival G r a j [a] (fun t => Marked.total G (t 0) j (P v) F) := by
    rw [Marked.total_cons,tsum_list]
    refine congrArg (Marked.read G r a (P v) F [a] + ·) (Finset.sum_congr rfl fun j _ => ?_)
    exact Marked.suffix G r a _ hf [a] j
  unfold flow
  rw [Finset.sum_congr rfl (fun v (_ : v ∈ T) => h v),Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm,nextStep]
  exact Finset.sum_congr rfl fun j _ =>
    (arrival_sum G T _ _ _ _ (F := fun v t => Marked.total G (t 0) j (P v) F)
      (fun v => Marked.total_measurable G _ _ hf)).symm

theorem recursion (hf : Measurable F) :
    flow G T P F a r * Z G r = stay G a r (step G T P a F) := by
  rw [split G T P a r hf,add_mul,Finset.sum_mul,
    nextStep_eq G a r (measurable_flow G T P hf)]
  unfold step
  rw [stay_add G a r (measurable_finish T P a hf)]
  congr 1
  have h (v : D) : Measurable (fun s => if a = P v then F s else 0) := by
    by_cases h : a = P v
    · simp only [ite_eq_left h]
      exact hf
    · simp only [ite_eq_right h]
      exact measurable_const
  unfold finishAt
  rw [stay_sum G a r T h]
  exact Finset.sum_congr rfl fun v _ => last G a r (P v) F

end Stop
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
