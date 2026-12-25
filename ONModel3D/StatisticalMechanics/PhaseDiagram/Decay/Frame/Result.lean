module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Frame.Field
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Frame.Power
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Frame.Wick

/-! The consequences P1, P2 and P3 of quadratic growth of the susceptibility at a
boundary state, plateau/drift.md. The field form of P2 is `field_limit`, the
uniform direction in P1 is `amplitude_limit`. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Frame

open Filter MeasureTheory
open Combine (Quadratic)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

/-- P3, the lower bound of the second charge at every radius. -/
theorem double_lower (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hq : Quadratic ν) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℕ, 0 < R → c / (R : ℝ) ^ 2 ≤ double i j ν R := by
  obtain ⟨A, hA, ht⟩ := amplitude hN h hij hq
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (ht.eventually (lt_mem_nhds (half_lt_self hA)))
  let c := min (A / 2) (axial i j ν R₀)
  have hc : 0 < c := lt_min (half_pos hA) (Growth.axial_pos h hij R₀)
  refine ⟨c ^ 2, by positivity, fun R hR => ?_⟩
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  refine le_trans ?_ (axial_sq_le_double h hij R)
  rw [← div_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  rw [div_le_iff₀ (by positivity)]
  rcases le_total R₀ R with h₁ | h₁
  · linarith [hR₀ R h₁, min_le_left (A / 2) (axial i j ν R₀)]
  · exact ((min_le_right _ _).trans (Growth.axial_anti h hij h₁)).trans
      (le_mul_of_one_le_right (Growth.axial_pos h hij R).le hR')

/-- All consequences used by the other modules. -/
theorem frame (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hq : Quadratic ν) :
    Ratio.Far.Amplitude i j ν ∧ Ratio.Far.Newtonian i j ν ∧ Ratio.Far.Wick i j ν ∧
      ∃ c : ℝ, 0 < c ∧ ∀ R : ℕ, 0 < R → c / (R : ℝ) ^ 2 ≤ double i j ν R :=
  ⟨amplitude hN h hij hq, newtonian hN h hij hq, wick hN h hij hq, double_lower hN h hij hq⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Frame
