module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Borel
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Moving the reading by a lattice step along the normal amounts
to moving the observation plane in the opposite direction. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source

open Filter MeasureTheory Stress.Fixed
open StatisticalMechanics hiding move
open Construction.Displacement (step centralWord)
open WallFilter (grad borel_grad)
open Thermal.Exclusion.Detection.Mixing (borel borel_zero)
open Thermal.Exclusion.Detection.Positive.Transfer (move)
open Stiffness.Markov (reindex)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {X : Observable}

private theorem offset (hX : IsBoundedObservable X) {n m : ℕ} {v : Site}
    (hv : v + Pi.single 2 (m : ℤ) = Pi.single 2 (n : ℤ)) :
    borel n (shift v X) = borel m X := by
  have he : shift v X ∘ reindex (move n).symm = X ∘ reindex (move m).symm := by
    funext σ
    refine congrArg X (funext fun x => congrArg σ ?_)
    change -Pi.single 2 (n : ℤ) + (v + x) = -Pi.single 2 (m : ℤ) + x
    rw [← hv]
    abel
  apply Lp.ext
  have hh := borel_zero (X := shift v X) (hX.translate v) n
  rw [he] at hh
  exact hh.trans (borel_zero hX m).symm

theorem borel_axis (hX : IsBoundedObservable X) (R : ℝ) (n : ℕ) :
    borel (n + 1) (grad R X 2) = (R / 2) • (borel n X - borel (n + 2) X) := by
  have hv : step 2 + Pi.single 2 (n : ℤ) = Pi.single 2 ((n + 1 : ℕ) : ℤ) := by
    rw [step, ← Pi.single_add, add_comm, Nat.cast_add, Nat.cast_one]
  have hw : -step 2 + Pi.single 2 ((n + 2 : ℕ) : ℤ) = Pi.single 2 ((n + 1 : ℕ) : ℤ) := by
    rw [step, ← Pi.single_neg, ← Pi.single_add]
    congr 1
    omega
  rw [borel_grad hX, offset hX hv, offset hX hw]

theorem borel_second (hX : IsBoundedObservable X) (n : ℕ) :
    (borel n X - borel (n + 2) X) - (borel (n + 2) X - borel (n + 4) X) =
      (4 : ℝ) • borel (n + 2) (centralWord [2, 2] X) := by
  have hg : IsBoundedObservable (grad 1 X 2) := by
    rw [WallFilter.grad_apply]
    exact ((hX.translate _).sub (hX.translate _)).smul _
  have he : centralWord [2, 2] X = grad 1 (grad 1 X 2) 2 := by simp [grad, centralWord]
  rw [he, borel_axis hg 1 (n + 1), borel_axis hX 1 n, borel_axis hX 1 (n + 2)]
  module

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source
