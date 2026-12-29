module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Driver
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Work
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Charge

/-! Time averaging preserves the signs of both the angular loss and the work term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo

open MeasureTheory Filter Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open StatisticalMechanics
open NonGaussian (betaChi)
open Plane (entropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p x : ℝ}

open UniqueCFT.Selection UniqueCFT.Selection.Loop

variable {α C t : ℝ}

theorem smooth_driver (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α)
    (hp : 0 < p) (hx : exp x ≤ 1/16)
    (hu : Paid (entropy ν) α C p x id t) :
    π * (smooth α (signal (entropy ν) (q p (exp x))) t - smooth α (pairLog (entropy ν)) t -
      exp x * smooth α (pairLog (entropy ν)) t -
        4 * smooth α (fun u => mix p (fun b => error (entropy ν) b u) x) t) +
        2*π * smooth α (fun u => mix p (fun b => work (entropy ν) b u) x) t ≤
      smooth α (driver (entropy ν) p x) t := by
  have hq := q_weighted hν ha p x t
  have hs := strip_weighted hν ha t
  have hw := work_weighted hν ha hp hx t
  have he : Weighted α (fun u => mix p (fun b => error (entropy ν) b u) x) t := hu.1
  have hd := (driver_weighted hν ha hp hx).all ha (driver_measurable hν hp x) t
  have h₁ := weighted_diff hq hs
  have h₂ := weighted_diff h₁ (hs.scale (exp x))
  have h₃ := weighted_diff h₂ (he.scale 4)
  have h := smooth_mono ha ((h₃.scale π).add (hw.scale (2*π))) hd (driver_lower hν hp hx)
  rwa [smooth_sum (h₃.scale π) (hw.scale (2*π)),smooth_scale,smooth_scale,
    smooth_diff h₂ (he.scale 4),smooth_diff h₁ (hs.scale (exp x)),smooth_diff hq hs,
    smooth_scale,smooth_scale] at h

theorem smooth_angle (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α)
    (hp : 0 < p) (hp' : p ≤ 1/2) (hx : exp x < 1/16)
    (hv : Paid (entropy ν) α C p x (fun b => b/2) t) :
    smooth α (fun u => angleRate (entropy ν) p (u,x)) t ≤
      128*π * smooth α (fun u => mix p (fun b => work (entropy ν) b u) x) t +
        16*π * smooth α (fun u => mix p (fun b => error (entropy ν) (b/2) u) x) t := by
  have hw := (work_weighted hν ha hp hx.le t).scale (128*π)
  have he := hv.1.scale (16*π)
  have h := smooth_mono ha (angle_weighted hν ha hp hx.le t) (hw.add he)
    (fun u => (angle hν hp hp' hx u).2)
  rwa [smooth_sum hw he,smooth_scale,smooth_scale] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo
end
