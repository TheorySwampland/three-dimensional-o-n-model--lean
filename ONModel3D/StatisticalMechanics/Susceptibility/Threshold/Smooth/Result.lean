module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Smooth.Point
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Smooth.Wall

/-! Recover finite moments of spatial differences of a local reading on
a common prediction wall. The translation range contains all averaging
kernels used below. The larger moment is needed only for the undifferenced
reading. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Smooth

open QuantumFieldTheory.SpinField.Planar
open Stress.Fixed (Observable)
open Stress.Fixed.Construction.Displacement (differences)
open Scaling.Thermal.Detect (freeCube prediction)
open Scaling.Thermal.Heated.Rigid.Truncate (high high_one)
open QFTInfra.LatticeMaximalCorrelation (shift_zero)
open QFTInfra.LatticeMaximalCorrelation renaming shift → moveBy

theorem control (P p k : ℕ) (hp : 0 < p) (hp' : 2*p ≤ P) :
    ∃ m W : ℕ, ∃ C : ℝ, 1 ≤ W ∧ 0 < C ∧
      ∀ {n : ℕ} {β B : ℝ} {X : Observable}, W ≤ n → 0 ≤ B → Continuous X →
        (∀ u ∈ box (n/8), high β P (moveBy u X) n ≤ B) →
        (∀ J : List (Fin 3), J.length ≤ m → ∀ u ∈ box (n/8),
          prediction β (moveBy u (differences J X)) n ≤ B / (n:ℝ)^J.length) →
        ∀ I : List (Fin 3), I.length ≤ k →
          high β p (differences I X) n ≤ C * B / (n:ℝ)^I.length := by
  refine ⟨order p k + k, width p k, constant p k, width_pos .., constant_pos .., ?_⟩
  intro n β B X hn hB hX hh hl I hi
  have hP : 0 < P := by omega
  let μ := (freeCube β n).toMeasure
  have hu : Bound (cost μ hP) (n/8) (table β n hX) B := by
    intro u hu
    exact (cost_mixed (β := β) (n := n) hP hX [] u).trans_le (hh u hu)
  have hl' (J : List (Fin 3)) (hJ : J.length = order p k + I.length) :
      Bound (cost μ Nat.one_pos) (n/8) (mixed J (table β n hX)) (B / (n:ℝ)^J.length) := by
    intro u hu
    rw [cost_mixed, high_one]
    exact hl J (hJ.trans_le (Nat.add_le_add_left hi _)) u hu
  have h := point (hp := hp) hp' hn hB hu I hi hl'
  rw [cost_mixed, shift_zero] at h
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Smooth
