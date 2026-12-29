module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Integrable
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Real.Pi.Bounds

/-! The shoulder charge can be averaged first in either variable. Both the full aperture and its half use the same upper bound at the observation time. -/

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
open Window.Pulse

variable {α δ C : ℝ} {d : ℝ → ℝ}

/-- One raw error estimate at each fixed shoulder opening. -/
def Local (S : Finset Sweep.Site → ℝ) (α δ C : ℝ) : Prop :=
  ∀ β ∈ Ioc 0 δ, ∀ t : ℝ,
    Weighted α (error S β) t ∧
      smooth α (error S β) t ≤ C * (β^(1/8:ℝ) * (1 + smooth α (Tube.arm S 1) t) +
        smooth α (signal S (far β)) t + smooth α (signal S (near β)) t)

def Local.admissible (d : ℝ → ℝ) : Prop := ∀ b > (0:ℝ), d b ∈ Ioc 0 b

theorem Local.admissible.mem (hd : Local.admissible d) {b B : ℝ} (hb : b ∈ Ioc 0 B) :
    d b ∈ Ioc 0 B :=
  ⟨(hd _ hb.1).1,(hd _ hb.1).2.trans hb.2⟩

theorem arm_nonneg (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α) (t : ℝ) :
    0 ≤ smooth α (Tube.arm (entropy ν) 1) t :=
  smooth_nonneg ha (Side.arm_nonneg (Plane.strip hν)) _

theorem Local.commute (h : Local (entropy ν) α δ C) (hν : IsFreeBoundaryState betaChi ν)
    (ha : 0 < α) (hC : 0 ≤ C) (hp : 0 < p) (hx : exp x ≤ δ) (hx' : exp x ≤ 1)
    (hd : Local.admissible d) (hm : Measurable d) (t : ℝ) :
    Weighted α (fun u => mix p (fun b => error (entropy ν) (d b) u) x) t ∧
    Integrable (fun z => smooth α (error (entropy ν) (d (exp x*z))) t) (Potential.Power.law p) ∧
    smooth α (fun u => mix p (fun b => error (entropy ν) (d b) u) x) t =
      ∫ z, smooth α (error (entropy ν) (d (exp x*z))) t ∂Potential.Power.law p := by
  let F := fun z => error (entropy ν) (d (exp x*z))
  have hs := Plane.strip hν
  have hf : Measurable (Function.uncurry F) :=
    measurable_soloError hs (measurable_exp.comp measurable_snd)
      (hm.comp (measurable_fst.const_mul (exp x)))
  let A := 1 + smooth α (Tube.arm (entropy ν) 1) t
  let Y := smooth α (straightLog (entropy ν)) t
  refine Solo.commute ha hp hf (C := C*(A+64*Y+1*Y)) ?_
  intro z hz
  have hb := hd.mem (time_aperture hx' hz)
  obtain ⟨hw,hu⟩ := h _ (hd.mem (time_aperture hx hz)) t
  refine ⟨fun u => Shoulder.soloError_nonneg hs (Plane.reflection hν)
    (Probe.Straight.Side.exterior hν) (exp_pos u) hb.1
    (hb.2.trans_lt (by linarith only [pi_gt_three])),hw,hu.trans ?_⟩
  refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) ?_) hC
  · exact mul_le_of_le_one_left (add_nonneg zero_le_one (arm_nonneg hν ha t))
      (rpow_le_one hb.1.le hb.2 (by norm_num))
  · exact signal_bound hν ha (far_measurable measurable_const measurable_id)
      (fun _ hθ => far_bound hb hθ) t
  · exact signal_bound hν ha (near_measurable measurable_const measurable_id)
      (fun _ hθ => near_bound hb hθ) t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo
end
