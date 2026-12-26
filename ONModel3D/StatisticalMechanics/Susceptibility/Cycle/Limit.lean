module

public import ONModel3D.StatisticalMechanics.Susceptibility.Cycle.Trace

/-! Dyadic cubic pressures converge to the same bulk value as the ordered
time and width limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Cycle

open Filter PhaseDiagram
open Pressure (bulk sectionLog cubePartition cubeGain)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ}

/-- The diagonal sequence with all integer widths has the same limit as the
ordered limit, by the area bound on the last two steps. -/
theorem diagonal_limit (hβ : 0 ≤ β) (hij : i ≠ j) (h t : ℝ) :
    Tendsto (fun n : ℕ => Real.log (Prism.fieldPartition β i j h t n n).re /
      (Fintype.card (Prism n n) : ℝ)) atTop (𝓝 (bulk β hij h t)) := by
  have hw := Section.tendsto_along hβ hij h t (M := fun n => n + 3) (tendsto_add_atTop_nat 3)
  have hs (c : ℝ) : Tendsto (fun n : ℕ => c / ((n+3 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3))
  have hu := (((hs 2).const_sub 1).mul hw).add (hs (2 * cap β h t))
  rw [sub_zero, one_mul, add_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hw hu
    (fun n => (diagonal_estimate hβ hij h t n).1)
    (fun n => (diagonal_estimate hβ hij h t n).2)

theorem cube_limit (hβ : 0 ≤ β) (hij : i ≠ j) (h t : ℝ) :
    Tendsto (fun k => Real.log (cubePartition β i j h t k) /
      Fintype.card (DyadicTorus k)) atTop (𝓝 (bulk β hij h t)) :=
  ((diagonal_limit hβ hij h t).comp index_tendsto).congr fun k => (cube_log β i j h t k).symm

/-- The chessboard partition function uses the zero-field, zero-tilt
reference in its denominator. -/
theorem tendsto (hβ : 0 ≤ β) (hij : i ≠ j) (h t : ℝ) :
    Tendsto (fun k : ℕ => cubeGain β i j h t k) atTop
      (𝓝 (bulk β hij h t - bulk β hij 0 0)) := by
  refine ((cube_limit hβ hij h t).sub (cube_limit hβ hij 0 0)).congr fun k => ?_
  rw [cubeGain, Real.log_div (cube_pos hβ hij h t k).ne' (cube_pos hβ hij 0 0 k).ne', sub_div]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Cycle
end
