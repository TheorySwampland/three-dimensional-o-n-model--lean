module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Exchange
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Power.Label
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Slot

/-! The expansion of one window of a table into its sites and the monotonicity of a
table in one window, for either sign, large-charge/tensorhardy.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg

open MeasureTheory
open Duration (Window windowed unit)
open Duration.Power (windowed_flip)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- One negative window is expanded into its sites. -/
theorem windowed_negative (P M : Multiset Window) (f : Window) :
    windowed i j ν P (f ::ₘ M) = f.sum fun x a => a * windowed i j ν P (unit x ::ₘ M) := by
  have he : f = f.sum fun x a => a • unit x := by
    simp only [unit, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum_single]
  rw [← Duration.slot_apply]
  conv_lhs => rw [he]
  rw [map_finsuppSum]
  simp only [map_smul, smul_eq_mul, Duration.slot_apply]

/-- One positive window is expanded into its sites. -/
theorem windowed_positive (P M : Multiset Window) (f : Window) :
    windowed i j ν (f ::ₘ P) M = f.sum fun x a => a * windowed i j ν (unit x ::ₘ P) M := by
  rw [windowed_flip, windowed_negative]
  exact Finsupp.sum_congr fun x _ => by rw [windowed_flip]

section Mono

variable (h : Threshold.BoundaryState β ν) (hij : i ≠ j) {P M : Multiset Window}
  (hP : ∀ v ∈ P, 0 ≤ v) (hM : ∀ v ∈ M, 0 ≤ v) {f g : Window} (hfg : f ≤ g)
include h hij hP hM hfg

/-- A table of nonnegative windows grows with each negative window. -/
theorem negative_mono : windowed i j ν P (f ::ₘ M) ≤ windowed i j ν P (g ::ₘ M) :=
  Duration.slot_mono (fun _ _ => Duration.windowed_nonneg h hij) hP hM hfg

/-- A table of nonnegative windows grows with each positive window. -/
theorem positive_mono : windowed i j ν (f ::ₘ P) M ≤ windowed i j ν (g ::ₘ P) M := by
  rw [windowed_flip, windowed_flip (g ::ₘ P)]
  exact negative_mono h hij hM hP hfg

end Mono

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg
end
