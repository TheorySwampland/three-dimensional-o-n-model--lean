module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior.Remove
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Removing the outer log likelihood leaves the actual conditional log ratio. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior

open Finset MeasureTheory Reference
open Meet.Reading (positive project total)
open Meet.Taylor (direction floor_log)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

variable {A : Type} [MeasurableSpace A] {p q : Letters A} {κ : ℝ}

theorem remove_direction (hp : ∀ W x, 0 < entries p W x) (hq : ∀ W x, 0 < entries q W x)
    (r n s : ℕ) (w : Word A (Tree.combine s r)) :
    let V := box (Tree.combine s r)
    let W := shell r n s
    let y := project (sdiff_subset : W ⊆ V) w
    remove p q r n s (direction p q W) w =
      Real.log ((entries p V w / entries p W y) / (entries q V w / entries q W y)) := by
  intro V W y
  change Real.log (entries p V w / entries q V w) - Real.log (entries p W y / entries q W y) =
    Real.log ((entries p V w / entries p W y) / (entries q V w / entries q W y))
  rw [Real.log_div (hp V w).ne' (hq V w).ne', Real.log_div (hp W y).ne' (hq W y).ne',
    Real.log_div (div_pos (hp V w) (hp W y)).ne' (div_pos (hq V w) (hq W y)).ne',
    Real.log_div (hp V w).ne' (hp W y).ne', Real.log_div (hq V w).ne' (hq W y).ne']
  ring

variable [Fintype A] [MeasurableSingletonClass A]

theorem direction_abs_le (hκ : 0 < κ) (hp : Lower p κ) (hq : Lower q κ)
    (W : Finset Site) (x : ↥W → A) :
    |direction p q W x| ≤ (W.card : ℝ) * |Real.log κ| := by
  obtain ⟨h₁, h₂⟩ := floor_log hκ hp W x
  obtain ⟨h₃, h₄⟩ := floor_log hκ hq W x
  rw [direction, Real.log_div (positive hp hκ W x).ne' (positive hq hκ W x).ne']
  exact abs_le.mpr ⟨by linarith only [h₁, h₄], by linarith only [h₂, h₃]⟩

theorem direction_second_le (hκ : 0 < κ) (hp : Lower p κ) (hq : Lower q κ) (W : Finset Site) :
    Meet.Mixing.second q W (direction p q W) ≤ (W.card : ℝ) * |Real.log κ| := by
  let B := (W.card : ℝ) * |Real.log κ|
  have hB : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  have hsq : Meet.Mixing.mean q W (fun x => direction p q W x ^ 2) ≤ B ^ 2 := calc
    (∑ x, entries q W x * direction p q W x ^ 2) ≤ ∑ x, entries q W x * B ^ 2 := by
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
      rw [← sq_abs (direction p q W x)]
      exact (sq_le_sq₀ (abs_nonneg _) hB).mpr (direction_abs_le hκ hp hq W x)
    _ = _ := by rw [← sum_mul, total, one_mul]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hB)

theorem outside_bound (κ : ℝ) (r : ℕ) :
    ∃ C > (0 : ℝ), ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {p q : Letters A}, 0 < κ → Lower p κ → Lower q κ → ∀ n s : ℕ,
      Meet.Mixing.second q (shell r n s) (direction p q (shell r n s)) ≤ C * (1 + (s : ℝ)) ^ 3 := by
  have hwidth : 0 < (width r : ℝ) := by exact_mod_cast width_pos r
  refine ⟨8 * (width r : ℝ) ^ 3 * (1 + |Real.log κ|), by positivity, ?_⟩
  intro A _ _ _ p q hκ hp hq n s
  have hs : (width s : ℝ) ≤ 2 * (1 + (s : ℝ)) := by
    unfold width
    push_cast
    linarith
  have hc : ((box (Tree.combine s r)).card : ℝ) = ((width r : ℝ) * (width s : ℝ)) ^ 3 := by
    rw [box_card]
    change ((width (Tree.combine s r) ^ 3 : ℕ) : ℝ) = _
    rw [Tree.width_combine, Nat.cast_pow, Nat.cast_mul]
  have hcard : ((shell r n s).card : ℝ) ≤ ((width r : ℝ) * (2 * (1 + (s : ℝ)))) ^ 3 := calc
    _ ≤ ((box (Tree.combine s r)).card : ℝ) := Nat.cast_le.mpr (card_le_card sdiff_subset)
    _ = _ := hc
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg hwidth.le (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left hs hwidth.le) 3
  calc
    _ ≤ ((shell r n s).card : ℝ) * |Real.log κ| := direction_second_le hκ hp hq _
    _ ≤ (((width r : ℝ) * (2 * (1 + (s : ℝ)))) ^ 3) * (1 + |Real.log κ|) :=
      mul_le_mul hcard (le_add_of_nonneg_left (by norm_num)) (abs_nonneg _) (by positivity)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior
end
