module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Discrepancy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Bound.Measurable
public import UniqueCFT.Entropy.Loop.ForceWork
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! Local bounds for the two payments at a fixed physical radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo

open MeasureTheory Filter Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open StatisticalMechanics
open NonGaussian (betaChi)
open Plane (entropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p x : ℝ}

theorem work_integrable (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (t : ℝ) :
    Integrable (fun z => work (entropy ν) (exp x*z) t) (Potential.Power.law p) := by
  obtain ⟨_,hb,_⟩ := force_data hν
  have hs := Plane.strip hν
  refine mix_integrable (f := fun b => work (entropy ν) b t) hp
    ((measurable_work hν).comp (measurable_id.prodMk measurable_const))
    (C := (exp t + exp t)*Shoulder.force (entropy ν) (exp t) (exp t) (1/16)) ?_ hx
  intro b h
  exact (Shoulder.payment_bound hs hb (exp_pos t) (exp_pos t) h
    (by linarith only [h.2,pi_gt_three])).trans
    (mul_le_mul_of_nonneg_left
      (hb.mono hs.submod hs.site (exp_pos t) (exp_pos t) h ⟨by norm_num,le_rfl⟩ h.2)
      (add_pos (exp_pos _) (exp_pos _)).le)

theorem error_integrable (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (t : ℝ) {a : ℝ} (ha : a ∈ Ioc 0 1) :
    Integrable (fun z => error (entropy ν) (exp x*z*a) t) (Potential.Power.law p) := by
  have hs := Plane.strip hν
  refine mix_integrable (f := fun b => error (entropy ν) (b*a) t) hp
    (measurable_soloError hs measurable_const (measurable_id.mul_const a))
    (C := 8*(|entropy ν {0}|+1)*exp t^2) ?_ hx
  intro b h
  exact abs_soloError hs _ ((mul_le_of_le_one_right h.1.le ha.2).trans (by linarith only [h.2]))

theorem half_integrable (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (t : ℝ) :
    Integrable (fun z => error (entropy ν) (exp x*z/2) t) (Potential.Power.law p) := by
  simpa only [mul_one_div] using error_integrable hν hp hx t
    (a := 1/2) ⟨by norm_num,by norm_num⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo
end
