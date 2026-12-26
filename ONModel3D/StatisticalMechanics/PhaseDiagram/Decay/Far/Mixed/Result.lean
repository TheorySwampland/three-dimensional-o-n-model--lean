module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.Predict.Test

/-! The order two of replica/reserve.md (2). The comparison of the bounded
observables is by strong prediction and the traceless replacement. The two
paths in arrival/mixed.md (3) recover the lower bound on the second coefficient.
Together with the other two coefficients it gives the averaged fourth order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed

open Filter Finset MeasureTheory
open Duration (Window window windowed continuous_window)
open Threshold (BoundaryState)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}
open Constant (hard soft)
open Ratio (relative)
open Combine (IsShell)
open Backward (Paired)

theorem tested_close (hN : 3 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) (hr : Replace i j ν) (C : ℝ) :
    TestedClose i j ν C := by
  intro Q hQ s t ε hs ht hε U hU
  let η := ε * s * t ^ 2 / 40
  have hη : 0 < η := by positivity
  obtain ⟨b, hb⟩ := gap_bound hN h hij hq hr C hQ ht hη
  set w := 1000 * 2 ^ b
  have hw : b ≤ w := by
    have := (Nat.lt_two_pow_self (n := b)).le
    omega
  obtain ⟨δ, hδ, κ, hκ, M, m₀, hB⟩ := hb w hw
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp hU.2
  refine ⟨b, δ, hδ, κ, hκ, M, m₀ + m₁, fun m hm n hn hst hrel W hW => ?_⟩
  have hU' := Combine.shell_support (m := 1) (Nat.two_pow_pos (m + Q)) (by norm_num)
    (hm₁ m (by omega))
  rw [one_mul] at hU'
  set u := relative i j ν m
  have h1 := hB m (by omega) n hn hst hrel W hW
  have h2 := h1.product h (gap_charge hij m w u t) (window_charge hij W)
    (gap_continuous i j m w u t) ((continuous_window i j W).pow 2)
    (fun _ _ => gap_local hQ w u t) (by positivity : 0 < 4 / (s * t ^ 2 * 2 ^ m))
    (continuous_change i j m w u s t (U m)) (fun _ _ => change_local hQ hU' w u s t)
    (change_le i j m w u hs ht (U m))
  rw [tested_sub]
  refine h2.trans (le_of_eq ?_)
  simp only [η]
  field_simp
  ring

/-- On a sufficiently late still interval the average coefficient of the two far
legs is at least six in units of the squared relative second charge. -/
theorem second (hN : 3 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) (hs : Selected i j ν) (C : ℝ) :
    Second i j ν (1 / 16) (1 / 8) C :=
  second_of_tested (by omega) h hij hq hs (tested_close hN h hij hq hs.replace C)

/-- The input to `Backward.Double.axial_decay_of_second`. -/
theorem eventually_second (hN : 3 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) (hs : Selected i j ν) :
    ∃ C₁ : ℝ, ∀ C, C₁ ≤ C → Second i j ν (1 / 16) (1 / 8) C :=
  ⟨0, fun C _ => second hN h hij hq hs C⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed
end
