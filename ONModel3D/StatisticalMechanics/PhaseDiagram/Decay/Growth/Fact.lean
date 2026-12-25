module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Profile
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Near

/-! The elementary facts of `Growth.Profile` hold for every boundary state. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth

open MeasureTheory

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

theorem profile (h : Threshold.BoundaryState β ν) (hij : i ≠ j) : Profile i j ν where
  nonneg := Chain.table_nonneg hij h
  flip := table_flip i j ν
  neutral _ _ := table_neutral h.isotropic hij
  empty := table_zero i j ν
  shift := table_translate h.stationary
  one := table_pair h.stationary
  two := table_double h.stationary
  even := charge_neg h.stationary
  axis_le := charge_le_axis h hij one_ne_zero
  anti := axial_anti h hij
  pos := axial_pos h hij
  le_one r := (le_abs_self _).trans (abs_charge_le_one hij h.stationary 1 (axis r))
  double_anti := double_anti h hij
  double_pos := double_pos h hij
  convex := axial_convex h hij
  double_convex := double_convex h hij
  near c := by
    obtain ⟨ε, he, hn⟩ := axial_near c
    exact ⟨ε, he, fun r w hr hc hw => hn h hij r w hr
      ((axial_anti h hij (by omega)).trans hc) hw⟩
  double_near c := by
    obtain ⟨ε, he, -, hn⟩ := charge_near c
    refine ⟨ε, he, fun r w hr hc hw => ?_⟩
    rw [double_sq h hij] at hc ⊢
    rw [double_sq h hij] at hc
    exact hn h hij two_ne_zero r w hr
      ((charge_anti h hij two_ne_zero (by omega)).trans hc) hw

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth
