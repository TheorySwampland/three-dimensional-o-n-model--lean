module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Prefix.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Profile
import UniqueCFT.Selection.Loop.Envelope

/-! The unit arm bound is uniform under all exponential time averages. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time

open Filter MeasureTheory Real Set
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open scoped Topology
open StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open NonGaussian (betaChi)
open Plane (entropy)

open Window.Pulse

namespace Prefix

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {α C : ℝ}

theorem smooth_bound_of (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α)
    (hc : ∀ t, Tube.arm (entropy ν) 1 t ≤ C) (t : ℝ) :
    smooth α (Tube.arm (entropy ν) 1) t ≤ C := by
  have h := integral_mono (arm hν ha t) ((kernel_integrable ha).mul_const C)
    (fun v => mul_le_mul_of_nonneg_left (hc (t+v)) (timeKernel_nonneg ha v))
  rw [integral_mul_const,kernel_mass ha,one_mul] at h
  exact h

theorem charge_of (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α)
    (hC : 0 ≤ C) (hc : ∀ t, Tube.arm (entropy ν) 1 t ≤ C) (p t : ℝ) :
    smooth α (Tube.arm (entropy ν) 1) t ≤
      C * (1 + smooth α (Solo.signal (entropy ν) (Solo.q p 1)) t) := by
  have hn := Solo.Profile.nonneg (Plane.strip hν) (f := Solo.q p 1)
    (fun _ h => le_min (rpow_nonneg (div_nonneg h.1.le zero_le_one) _) zero_le_one)
  rw [mul_add, mul_one]
  exact (smooth_bound_of hν ha hc t).trans
    (le_add_of_nonneg_right (mul_nonneg hC (smooth_nonneg ha hn t)))

end Prefix

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time
