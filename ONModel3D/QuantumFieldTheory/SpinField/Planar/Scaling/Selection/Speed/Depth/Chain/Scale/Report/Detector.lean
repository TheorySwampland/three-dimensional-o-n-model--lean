module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Detector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Distance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite detector readings are controlled by the weighted second mixture moment. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report

open Asymptotics Filter Finset MeasureTheory Reference
open Meet (contrast)
open Meet.Reading (record)
open Recovery.Letter (Word)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

theorem entry_le (a : ℕ) (p q : Letters A) (N : ℕ) (v : Word A N) :
    |entries p (box N) v - entries q (box N) v| ≤
      (2 * (1 + (N : ℝ)) ^ a) * distance 2 a p q := by
  classical
  let x := entries p (box N) v
  let y := entries q (box N) v
  have hx : 0 ≤ x := measureReal_nonneg
  have hy : 0 ≤ y := measureReal_nonneg
  have hsum : 0 ≤ x + y := add_nonneg hx hy
  have hx' : x ≤ 1 := measureReal_le_one
  have hy' : y ≤ 1 := measureReal_le_one
  have hsum' : x + y ≤ 2 := by linarith only [hx', hy']
  have hsquare : (x + y) ^ 2 ≤ 4 * ((x + y) / 2) := by
    nlinarith only [mul_nonneg hsum (sub_nonneg.mpr hsum')]
  have habs : |x - y| = (x + y) * |contrast x y| := by
    rw [contrast, abs_div, abs_of_nonneg hsum]
    by_cases hz : x + y = 0
    · have hxy : x = y := by linarith only [hx, hy, hz]
      rw [hz, zero_mul, hxy, sub_self, abs_zero]
    · rw [mul_comm, div_mul_cancel₀ _ hz]
  have hatom : (x + y) / 2 * |contrast x y| ^ 2 ≤ (record p q (box N)).moment 2 := by
    let f (w : Word A N) :=
      (entries p (box N) w + entries q (box N) w) / 2 *
        |contrast (entries p (box N) w) (entries q (box N) w)| ^ 2
    change f v ≤ ∑ w, f w
    have hf (w : Word A N) : 0 ≤ f w := by
      have h₁ : 0 ≤ entries p (box N) w := measureReal_nonneg
      have h₂ : 0 ≤ entries q (box N) w := measureReal_nonneg
      exact mul_nonneg (div_nonneg (add_nonneg h₁ h₂) zero_le_two) (sq_nonneg _)
    exact single_le_sum (fun w _ => hf w) (mem_univ v)
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by positivity)
    (distance_nonneg 2 a p q))).mp
  calc
    |x - y| ^ 2 = (x + y) ^ 2 * |contrast x y| ^ 2 := by rw [habs, mul_pow]
    _ ≤ 4 * ((x + y) / 2 * |contrast x y| ^ 2) :=
      (mul_le_mul_of_nonneg_right hsquare (sq_nonneg _)).trans_eq (mul_assoc _ _ _)
    _ ≤ 4 * (record p q (box N)).moment 2 := mul_le_mul_of_nonneg_left hatom (by positivity)
    _ ≤ 4 * ((1 + (N : ℝ)) ^ a * distance 2 a p q) ^ 2 :=
      mul_le_mul_of_nonneg_left (moment_le (by decide) a p q N) (by positivity)
    _ = ((2 * (1 + (N : ℝ)) ^ a) * distance 2 a p q) ^ 2 := by ring

theorem detector {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D : Detector A X) (a : ℕ) :
    ∃ C > (0 : ℝ), ∀ p q : Letters A, ‖D.read p - D.read q‖ ≤ C * distance 2 a p q := by
  have h := Chain.detector_bigO (l := (⊤ : Filter (Letters A × Letters A)))
    (p := Prod.fst) (q := Prod.snd) (w := fun s => distance 2 a s.1 s.2) D fun N v => by
    refine IsBigO.of_bound (2 * (1 + (N : ℝ)) ^ a) (Eventually.of_forall fun s => ?_)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (distance_nonneg 2 a s.1 s.2)] using
      entry_le a s.1 s.2 N v
  obtain ⟨C, hC, hb⟩ := h.exists_pos
  refine ⟨C, hC, fun p q => ?_⟩
  have hpq := eventually_top.mp hb.bound (p, q)
  simpa only [Real.norm_of_nonneg (distance_nonneg 2 a p q)] using hpq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report
end
