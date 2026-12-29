module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Bootstrap.Span
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Sampling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Recovering the angular estimates and arm table from a single span

The complete right-angle correction is four times its measured angular
moment. Its dyadic variation follows from the half-disk bound at all
positive radii, so no separate angular increment is assumed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse.Bootstrap

open MeasureTheory Set Filter Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step Arm.Slot.Step.Jump
open Window.Pulse StatisticalMechanics
open Critical NonGaussian
open Plane (entropy)
open Variation.Wedge (budget Span moment)
open Probe.Straight.Leakage (base Logarithmic)
open Potential (opening)
open UniqueCFT.Selection.WingMotion (freeSlope)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {C z : ℝ}
    {m : ℕ} {L : LatticeFamily} {p : RealTest}

variable (hν : IsFreeBoundaryState betaChi ν) (hc : 0 ≤ C)
    (h : Span (entropy ν) (future (budget (entropy ν))) m C)

include hν hc h

theorem dyadic : ∃ E : ℝ, ∀ n : ℕ,
    moment (entropy ν) (2^(n+1)) - moment (entropy ν) (2^n) ≤ E := by
  obtain ⟨_,K,hK,hp⟩ := physical hν hc h
  have hh := Variation.Wedge.kernel (Plane.strip hν) (Probe.Straight.Side.exterior hν)
    hK hp le_rfl
  have eq (x : ℝ) (hx : 0 < x) :
      Potential.Power.correction (Shoulder.Corner.Lo (entropy ν)) (π/2) (log x) =
        4 * moment (entropy ν) x := by
    rw [Potential.Power.correction,show 2*π/(π/2) = 4 by field_simp; norm_num]
    simp only [Potential.Power.firstMoment,exp_log hx]
    rfl
  refine ⟨2*π*K*|log 2|/4,fun n => ?_⟩
  have hx : 0 < (2:ℝ)^n := by positivity
  have hy : 0 < (2:ℝ)^(n+1) := by positivity
  have ht := hh.shift ⟨pi_div_two_pos,le_rfl⟩ (log (2^(n+1))) (log (2^n))
  rw [eq _ hy,eq _ hx,show log ((2:ℝ)^(n+1)) - log (2^n) = log 2 by
    rw [pow_succ,log_mul hx.ne' two_ne_zero,add_sub_cancel_left]] at ht
  linarith only [(abs_le.mp ht).2]

theorem reverse (hl : Potential.Power.Linear (Radial.mean (entropy ν) ∘ opening base)) :
    (∀ z : ℝ, exp z ≤ 1 → Probe.Straight.Leakage (entropy ν) (opening z)) ∧
      Radial.Reverse (entropy ν) := by
  obtain ⟨ha,hp⟩ := physical hν hc h
  obtain ⟨_,_,hK,hd,hw⟩ := Prior.rectangle
  exact Reverse.physical (Plane.box hν) (Plane.strip hν) (Plane.reflection hν)
    (Probe.Straight.Side.exterior hν) hK hw hd ha hl hp

theorem estimate (hl : Logarithmic (Radial.mean (entropy ν) ∘ opening base))
    (hz : exp z ≤ 1/2000000) :
    Potential.Radial.Estimate (Probe.Straight.arm (entropy ν)) (Tube.reading (entropy ν))
      (freeSlope (entropy ν)) (opening z) (1/16) := by
  obtain ⟨⟨_,_,ha⟩,_⟩ := physical hν hc h
  obtain ⟨_,hm⟩ := dyadic hν hc h
  exact Reverse.plane_estimate hν Prior.rectangle (fun r hr => ha r (zero_lt_one.trans_le hr))
    hm hl hz

theorem table (hL : IsRawField L) (hp : p ≠ 0)
    (he : Arm.Exterior (Arm.probe ν L p) (clusterLaws ν L p) (entropy ν)) :
    ∃ f, Arm.Table ν L p (entropy ν) f := by
  obtain ⟨ht,hs,_⟩ := contact hν hc h
  obtain ⟨_,_,hK,_,hw⟩ := Prior.rectangle
  exact Arm.table hν hL hp (Plane.box hν) (Plane.strip hν).translate hK hw ht hs he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse.Bootstrap
end
