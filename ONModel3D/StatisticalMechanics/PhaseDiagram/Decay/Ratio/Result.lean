module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Size
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Halving
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Axis

/-! The two conclusions of summable/triangle.md for a boundary state. The costs
of the scales, the positivity of the defect and the Hilbert–Schmidt bound are
the inputs of `Input.lean`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio

open Finset MeasureTheory
open Duration (Window two)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}
  {μ e : ℕ → ℝ}

theorem relative_pos (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (n : ℕ) :
    0 < relative i j ν n :=
  div_pos (Real.sqrt_pos.mpr (Growth.charge_axis_pos h hij two_ne_zero _))
    (mul_pos (Real.sqrt_pos.mpr two_pos) (Growth.axial_pos h hij _))

/-- One logarithm for the defect of an interval of scales, triangle.md (1). -/
theorem interval_defect (h : Threshold.BoundaryState β ν) (hN : 2 ≤ N.val) (hij : i ≠ j)
    (hp : Positive i j ν) (hc : IsCost i j ν μ e) (ht : Transfer i j ν e) (hs : Single i j ν μ)
    (hh : Hilbert i j ν) (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : Window) (a b : ℕ), IsSource p (2 ^ a / 1000) → a ≤ b →
      defect i j ν p (wave b - wave a) (wave b - wave a) + two i j ν p (wave b - wave a) ^ 2 ≤
        C * Real.log (2 + (b - a : ℕ)) *
          (∑ l ∈ Ico a b, μ l + ((1 + (b - a : ℕ) : ℝ) ^ M)⁻¹) :=
  triangle (Growth.reflected h).1 hp hc ht hs hh (moderate h hN hij) M

/-- The reciprocal logarithms of the lengths of disjoint halvings of the second
charge are summable, triangle.md, before (6). -/
theorem halving_summable (h : Threshold.BoundaryState β ν) (hN : 2 ≤ N.val) (hij : i ≠ j)
    (hp : Positive i j ν) (hc : IsCost i j ν μ e) (ht : Transfer i j ν e) (hs : Single i j ν μ)
    (hh : Hilbert i j ν) (hu : Steady i j ν) (hD : Drop i j ν) {a b : ℕ → ℕ}
    (hab : ∀ k, a k < b k)
    (hd : Pairwise fun k l => Disjoint (Ico (a k) (b k)) (Ico (a l) (b l)))
    (hb : ∀ k, relative i j ν (b k) ≤ relative i j ν (a k) / 2) :
    Summable fun k => 1 / Real.log (2 + (b k - a k : ℕ)) :=
  halving (Growth.reflected h).1 hp hc ht hs hh (moderate h hN hij)
    (fun n => (relative_pos h hij n).le) hu hD hab hd hb

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio
end
