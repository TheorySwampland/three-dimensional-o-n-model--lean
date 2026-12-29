module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Selection.Exit
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-! The single-coordinate trial changes only the surviving tail. The continuing branch keeps its conditional weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid

open Finset MeasureTheory

open Equator.Window.Ramp.Budget.Plan
open Equator.Window.Ramp.Budget.Plan.Scale

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N) {i : ℕ}

private theorem first_indicator (S : Set t.StopIndex) (x : ℝ) :
    (∫ j, S.indicator (fun _ => x) j ∂t.firstExit.toMeasure) =
      t.firstExit.toMeasure.real S * x := by
  rw [integral_indicator (Set.to_countable S).measurableSet,setIntegral_const,smul_eq_mul]

theorem split (hi : i < t.f) (F G : t.StopIndex → ℝ) {u v w e : ℝ}
    (h₀ : ∀ j : t.StopIndex, j.val < i → F j = G j)
    (h₁ : ∀ j : t.StopIndex, i ≤ j.val → F j = u)
    (h₂ : ∀ j : t.StopIndex, j.val = i → G j = v)
    (h₃ : ∀ j : t.StopIndex, i < j.val → G j = w)
    (h : u ≤ (1-t.continuation i)*v + t.continuation i*w + e) :
    (∫ j, F j ∂t.firstExit.toMeasure) ≤
      (∫ j, G j ∂t.firstExit.toMeasure) + t.survival i * e := by
  let j₀ : t.StopIndex := ⟨i,by omega⟩
  let A : Set t.StopIndex := {j | i ≤ j.val}
  let B : Set t.StopIndex := {j₀}
  let C : Set t.StopIndex := {j | i+1 ≤ j.val}
  have he : (fun j => F j - G j) = fun j =>
      A.indicator (fun _ => u) j - B.indicator (fun _ => v) j -
      C.indicator (fun _ => w) j := by
    funext j
    simp only [A,B,C,Set.indicator,Set.mem_ofPred_eq,Set.mem_singleton_iff,Fin.ext_iff,j₀]
    rcases lt_trichotomy j.val i with hj|hj|hj
    · simp [h₀ j hj,hj.not_ge,hj.ne,show ¬i+1 ≤ j.val by omega]
    · simp [h₁ j hj.ge,h₂ j hj,hj]
    · simp [h₁ j hj.le,h₃ j hj,hj.ne',show i+1 ≤ j.val by omega,hj.le]
  rw [← sub_le_iff_le_add',← integral_sub .of_finite .of_finite,he,
    integral_sub .of_finite .of_finite,integral_sub .of_finite .of_finite,
    t.first_indicator,t.first_indicator,t.first_indicator]
  unfold A B C
  rw [t.firstExit_tail hi.le,t.firstExit_point,t.firstExit_tail hi,t.survival_next]
  change t.survival i * u - t.stopWeight i * v - _ ≤ _
  rw [t.stopWeight_eq hi]
  linarith only [mul_le_mul_of_nonneg_left h (t.survival_pos i).le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid
end
