module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer.Mirror
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Smooth.Average
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Smooth.Interpolate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Definition

/-! The table contains the translates of a single observation, all
predicted from the same wall. Differences are taken before the update. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Smooth

open MeasureTheory
open QuantumFieldTheory.SpinField.Planar
open Stress.Fixed (Observable)
open Stress.Fixed.Construction.Displacement (differences)
open Stress.Fixed.Construction.Displacement renaming step → axisStep
open Scaling.Thermal.Detect (freeCube gibbsAverage prediction)
open Scaling.Thermal.Heated.Rigid.Truncate (high)
open QFTInfra.LatticeMaximalCorrelation (shift_shift shift_zero incr shift_sub)
open QFTInfra.LatticeMaximalCorrelation renaming shift → moveBy

variable {p P n : ℕ} {β : ℝ} {X : Observable}

def wall (β : ℝ) (n : ℕ) (hX : Continuous X) : C(SpinConfiguration 2, ℝ) :=
  ⟨gibbsAverage β (box (n-1)) X, Scaling.Thermal.Heated.Rigid.continuous_update _ hX⟩

theorem cost_wall (hp : 0 < p) (hX : Continuous X) :
    cost (freeCube β n).toMeasure hp (wall β n hX) = high β p X n := by
  rw [cost_eq]
  rfl

theorem high_mono (hp : 0 < p) (hle : p ≤ P) (hX : Continuous X) :
    high β p X n ≤ high β P X n := by
  rw [← cost_wall hp hX, ← cost_wall (hp.trans_le hle) hX]
  exact cost_mono hle _

def table (β : ℝ) (n : ℕ) (hX : Continuous X) : Table C(SpinConfiguration 2, ℝ) :=
  fun u => wall (X := moveBy u X) β n (hX.comp (continuous_shift u))

theorem mixed_table (hX : Continuous X) (I : List (Fin 3)) :
    mixed I (table β n hX) = table β n (Transfer.continuous_differences hX I) := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    rw [mixed, ih]
    funext u
    ext σ
    let μ := (updateLaw β (box (n-1)) σ).toMeasure
    let Y := differences I X
    have hc (v : Site) : Integrable (moveBy v Y) μ :=
      ((Transfer.continuous_differences hX I).comp (continuous_shift v)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    change (∫ τ, moveBy (u + axisStep i) Y τ ∂μ) - (∫ τ, moveBy u Y τ ∂μ) =
      ∫ τ, moveBy u (incr (axisStep i) Y) τ ∂μ
    rw [incr, shift_sub, shift_shift]
    exact (integral_sub (hc _) (hc _)).symm

theorem cost_mixed (hp : 0 < p) (hX : Continuous X) (I : List (Fin 3)) (u : Site) :
    cost (freeCube β n).toMeasure hp (mixed I (table β n hX) u) =
      high β p (moveBy u (differences I X)) n := by
  rw [mixed_table, table]
  exact cost_wall hp _

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Smooth
end
