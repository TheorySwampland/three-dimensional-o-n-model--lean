module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Prefix.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Definition

/-! The short-arm hypothesis is local at the center of the time
average. The supremum is finite before using the polygon bound
because every arm secant is bounded by the full straight slope. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained

open Filter MeasureTheory Set Real StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection (timeKernel_nonneg)
open UniqueCFT.Selection.Loop
open Probe.Straight Window.Pulse
open NonGaussian (betaChi)
open Plane (entropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {α t p A : ℝ}
variable {S : Finset Sweep.Site → ℝ} {M : ℝ}

def charge (S : Finset Sweep.Site → ℝ) (α p t : ℝ) :=
  smooth α (Solo.signal S (Solo.q p 1)) t

def peak (S : Finset Sweep.Site → ℝ) (α t : ℝ) :=
  ⨆ v : Ioc (0:ℝ) 1, (v:ℝ)^(1/4:ℝ) * smooth α (arm S v) t

structure Budget (S : Finset Sweep.Site → ℝ) (α p t A : ℝ) : Prop where
  one : 1 ≤ A
  signal : charge S α p t ≤ A
  arm : ∀ v ∈ Ioc (0:ℝ) 1, smooth α (Probe.Straight.arm S v) t ≤ v^(-1/4:ℝ) * A

theorem Budget.unit (h : Budget S α p t A) : smooth α (Tube.arm S 1) t ≤ A := by
  have he : Probe.Straight.arm S 1 = Tube.arm S 1 := by
    funext u
    rw [Probe.Straight.arm,div_one]
  simpa only [he,one_rpow,one_mul] using h.arm 1 ⟨zero_lt_one,le_rfl⟩

theorem peak_nonneg (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α) (t : ℝ) :
    0 ≤ peak (entropy ν) α t := by
  apply Real.iSup_nonneg
  exact fun v => mul_nonneg (rpow_nonneg v.property.1.le _)
    (smooth_nonneg ha (fun u => (Edge.arm_bounds (Plane.strip hν) v.property.1 u).1) t)

theorem at_peak (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α)
    {v : ℝ} (hv : v ∈ Ioc (0:ℝ) 1) (t : ℝ) :
    smooth α (arm (entropy ν) v) t ≤ v^(-1/4:ℝ)*peak (entropy ν) α t := by
  let F (u : Ioc (0:ℝ) 1) := (u:ℝ)^(1/4:ℝ) * smooth α (arm (entropy ν) u) t
  have h : BddAbove (range F) := by
    refine ⟨smooth α (straightLog (entropy ν)) t,forall_mem_range.mpr fun u => ?_⟩
    have hp := Edge.arm_bounds (Plane.strip hν) u.property.1
    apply (mul_le_of_le_one_left (smooth_nonneg ha (fun s => (hp s).1) t)
      (rpow_le_one u.property.1.le u.property.2 (by norm_num : (0:ℝ) ≤ 1/4))).trans
    exact integral_mono (Prefix.secant hν ha u.property.1 t) (Prefix.straight hν ha t)
      fun z => mul_le_mul_of_nonneg_left (hp _).2 (timeKernel_nonneg ha z)
  rw [neg_div,rpow_neg hv.1.le,le_inv_mul_iff₀ (rpow_pos_of_pos hv.1 _)]
  exact le_ciSup h (⟨v,hv⟩ : Ioc (0:ℝ) 1)

theorem budget (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α)
    (hz : 0 ≤ charge (entropy ν) α p t) :
    Budget (entropy ν) α p t (1+charge (entropy ν) α p t+peak (entropy ν) α t) := by
  have hh := peak_nonneg hν ha t
  refine ⟨by linarith,by linarith,fun v hv => ?_⟩
  exact (at_peak hν ha hv t).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (add_nonneg zero_le_one hz)) (rpow_nonneg hv.1.le _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained
end
