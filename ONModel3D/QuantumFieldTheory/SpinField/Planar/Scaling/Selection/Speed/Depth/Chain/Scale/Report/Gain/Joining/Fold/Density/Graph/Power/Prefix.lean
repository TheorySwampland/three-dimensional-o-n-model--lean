module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Record
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Multiply the actual ratios in clock order. Only a zeroth-order step preserves the current degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Power

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1024

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move
open Line (fee)
open scoped Topology Classical

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X}
    {r ρ σ : ℝ}

abbrev Steps (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  ℤ → ℕ → Family ℕ X ℝ

def run (r : ℝ) (J : Steps X) (a : ℤ) : ℕ → Family ℕ X ℝ
  | 0 => fun _ => constFormalMultilinearSeries ℝ X 1
  | j+1 => r • Series.product (ContinuousLinearMap.mul ℝ ℝ) (J a j) (run r J a j)

def Safe (r : ℝ) (J : Steps X) (s : ℕ) : Prop :=
  ∀ a j, r * ‖J a j s 0‖ ≤ 1

private theorem unit_bound : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => norm_mul_le x y

private theorem convolve (U V : Family ℕ X ℝ) (s n : ℕ) :
    ‖Series.product (ContinuousLinearMap.mul ℝ ℝ) U V s n‖ ≤
      ∑ i ∈ range (n+1), ‖U s i‖ * ‖V s (n-i)‖ := by
  rw [Series.product]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  rw [dite_eq_left (Nat.le_of_lt_succ (mem_range.mp hi))]
  refine (Series.block_bound _ _ _ _).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) unit_bound)
    (norm_nonneg _)

theorem next_bound {J : Steps X} {s : ℕ} (hr : 0 ≤ r) (hs : Safe r J s)
    (a : ℤ) (j n : ℕ) :
    ‖run r J a (j+1) s n‖ ≤ ‖run r J a j s n‖ +
      r * ∑ i ∈ range n, ‖J a j s (i+1)‖ * ‖run r J a j s (n-(i+1))‖ := by
  rw [run]
  change ‖r • Series.product (ContinuousLinearMap.mul ℝ ℝ) (J a j) (run r J a j) s n‖ ≤ _
  refine (norm_smul_of_nonneg hr
    (Series.product (ContinuousLinearMap.mul ℝ ℝ) (J a j) (run r J a j) s n)).trans_le ?_
  refine (mul_le_mul_of_nonneg_left (convolve _ _ s n) hr).trans ?_
  rw [sum_range_succ',Nat.sub_zero,mul_add,add_comm,← mul_assoc]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (hs a j)) le_rfl

theorem next_diag (r : ℝ) (J : Steps X) (a : ℤ) (j s n : ℕ) (x : X) :
    run r J a (j+1) s n (fun _ => x) =
      r * ∑ i ∈ range (n+1), J a j s i (fun _ => x) *
        run r J a j s (n-i) (fun _ => x) := by
  rw [run]
  change r * (Series.product (ContinuousLinearMap.mul ℝ ℝ) (J a j) (run r J a j)
    s n (fun _ => x)) = _
  rw [Series.diag]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Power
end
