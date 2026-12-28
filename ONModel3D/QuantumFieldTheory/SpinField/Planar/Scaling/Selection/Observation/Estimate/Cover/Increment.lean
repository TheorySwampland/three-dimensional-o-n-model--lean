module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Increment.Price
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Free-wall prediction prices for magnetic insertions. Every fixed
order is uniform over its coordinate and direction choices. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Increment

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Thermal.Dose.Transport (magnet magnet_pos)
open Common (spin spin_local)
open Shell (mirror)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

open QFTInfra.LatticeMaximalCorrelation (incr)
open Construction.Displacement renaming step → axisStep

theorem first (hν : IsFreeBoundaryState betaChi ν) (hd : Shell.Detects ν) :
    ∃ C > (0:ℝ), ∀ᶠ L : ℕ in atTop, ∀ (d : Fin 2) (j : Fin 3),
      prediction (incr (axisStep j) (spin d)) L ≤ C * magnet ν L / L := by
  obtain ⟨C,hC,h⟩ := transfer hν Current.bounded_twist hd (by decide : 0 < 1)
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with L hL d j
  simpa only [Construction.Displacement.differences, pow_one] using hL d [j] rfl

theorem second (hν : IsFreeBoundaryState betaChi ν) (hd : Shell.Detects ν) :
    ∃ C > (0:ℝ), ∀ᶠ L : ℕ in atTop, ∀ (d : Fin 2) (j k : Fin 3),
      prediction (incr (axisStep j) (incr (axisStep k) (spin d))) L ≤
        C * magnet ν L / (L:ℝ)^2 := by
  obtain ⟨C,hC,h⟩ := transfer hν Current.bounded_twist hd (by decide : 0 < 2)
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with L hL d j k
  exact hL d [j,k] rfl

/-- The free critical law supplies detection through the cylinder bound. -/
theorem order (hν : IsFreeBoundaryState betaChi ν) {n : ℕ} (hn : 0 < n) :
    ∃ C > (0:ℝ), ∀ᶠ L : ℕ in atTop, ∀ (d : Fin 2) (I : List (Fin 3)), I.length = n →
      prediction (Construction.Displacement.differences I (spin d)) L ≤ C * magnet ν L / (L:ℝ)^n :=
  transfer hν Current.bounded_twist (Shell.detects hν Current.bounded_twist) hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Increment
