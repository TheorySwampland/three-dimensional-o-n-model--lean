module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Solo
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Drift.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact.Balance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The smoothed thermal arm gap is bounded by the full three-term drift reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift

open Filter Real Set MeasureTheory
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Equator.Loop.Time (work)
open Equator.Loop.Time.Drift (span span_mem)
open Equator.Loop.Time.Solo (smooth_diff)

variable {p x α : ℝ}

theorem arm_positive (_hI : Input) (τ : Length.Band) (ha : 0 < α) (k : ℕ) (t : ℝ) :
    0 ≤ smooth α (Equator.Loop.Probe.Straight.arm (Surface.entropy τ) (span k)) t :=
  smooth_nonneg ha (fun u => (Equator.Loop.Probe.Straight.Edge.arm_bounds (Surface.strip τ)
    (span_mem k).1 u).1) t

theorem reading_nonneg (hI : Input) (τ : Length.Band) (ha : 0 < α)
    (hp : 0 < p) (hx : exp x ≤ 1/16) (k : ℕ) (t : ℝ) :
    0 ≤ Equator.Loop.Time.Drift.reading (Surface.entropy τ) α p k x t := by
  have hw := smooth_nonneg ha (Solo.work_positive hI τ hp hx) t
  have hc := Solo.cap_nonneg hI τ ha p x t
  exact add_nonneg (add_nonneg (mul_nonneg (by positivity) (abs_nonneg _))
    (mul_nonneg pi_pos.le hw)) (mul_nonneg hp.le hc)

theorem gap_le (hI : Input) (τ : Length.Band) (ha : 0 < α) (hp : 0 < p) (hx : exp x ≤ 1/16)
    (k : ℕ) (t : ℝ) :
    π/4 * smooth α (Contact.gap τ (span k)) t ≤ Equator.Loop.Time.Drift.reading (Surface.entropy τ) α p k x t := by
  have hw := smooth_nonneg ha (Solo.work_positive hI τ hp hx) t
  have hc := Solo.cap_nonneg hI τ ha p x t
  have he : smooth α (Contact.gap τ (span k)) t =
      smooth α (Equator.Loop.Probe.Straight.arm (Surface.entropy τ) (span k)) t -
        smooth α (pairLog (Surface.entropy τ)) t :=
    smooth_diff (Prefix.secant hI τ ha (span_mem k).1 t) (Solo.strip_weighted hI τ ha t)
  rw [he,Equator.Loop.Time.Drift.reading]
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity : 0 ≤ π/4)).trans
    ((le_add_of_nonneg_right (mul_nonneg pi_pos.le hw)).trans
      (le_add_of_nonneg_right (mul_nonneg hp.le hc)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift
end
