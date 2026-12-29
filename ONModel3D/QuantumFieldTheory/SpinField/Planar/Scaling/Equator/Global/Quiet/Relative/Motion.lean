module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Recovery.Relative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Quiet tables pay for the unsmoothed work on every fixed
observation interval. The same estimate is used for both labels
of the angular comparison. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Relative

open Filter MeasureTheory Real Set StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open NonGaussian (betaChi)
open Plane (entropy)
open Loop.Time Loop.Time.Recovery

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {α p z γ : ℝ} {t : ℕ → ℝ}

theorem motion (hν : IsFreeBoundaryState betaChi ν)
    (h : Calm (entropy ν) α p z γ t) :
    Cost t γ (fun j => Fixed.motion (entropy ν) p (Window.aperture z j)) := by
  refine ((h.toll hν).scale (inv_pos.mpr pi_pos).le).raw h.alpha
    (.of_forall fun j => integral_of_weighted h.alpha
      (Solo.work_weighted hν h.alpha h.power.1 (h.aperture_small j) 0))
    (.of_forall fun j => Solo.work_positive hν h.power.1 (h.aperture_small j))
    (.of_forall fun j => Solo.work_weighted hν h.alpha h.power.1 (h.aperture_small j)) ?_
  filter_upwards with j u
  rw [le_inv_mul_iff₀ pi_pos,Drift.reading]
  exact (le_add_of_nonneg_left (mul_nonneg (by positivity) (abs_nonneg _))).trans
    (le_add_of_nonneg_right (mul_nonneg h.power.1.le
      (Solo.cap_nonneg hν h.alpha p (Window.aperture z j) u)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Relative
