module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Sensor
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A fixed compact set of distortion, density and width parameters.
The differentiated profiles are zero outside a uniform compact set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open scoped Topology

variable {t s u : ℝ} {x y q z : Point 2}

open Equator.Quiet.Profile.Insertion (kernel cut kernel_smooth cut_smooth)
open Metric

theorem localKernel_smooth (hq : ‖q‖ ≤ 1/100) (z : Point 2) :
    ContDiffAt ℝ 1 (Function.uncurry localKernel) (q,z) := by
  by_cases hz : ‖z‖ ≤ 16
  · have he := denominator_small hq hz (show |(1:ℝ)| ≤ 1 by norm_num)
    have hd : ContDiff ℝ 1 (fun p : Point 2 × Point 2 => denominator p.1 p.2 1) := by
      simp only [denominator,quadratic_dot,dotProduct]
      fun_prop
    have hn : ContDiff ℝ 1 (fun p : Point 2 × Point 2 =>
        p.2 + (1 * quadratic p.2) • p.1) := by
      simp only [quadratic_dot,dotProduct]
      fun_prop
    have hp : ContDiffAt ℝ 1 (fun p : Point 2 × Point 2 => path p.1 p.2 1) (q,z) :=
      (hd.contDiffAt.inv (show denominator q z 1 ≠ 0 by linarith only [he])).smul hn.contDiffAt
    exact (((cut_smooth 3).of_le (by simp)).comp contDiff_snd).contDiffAt.mul
      (((kernel_smooth 1).of_le (by simp)).contDiffAt.comp (q,z) hp)
  refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
  have hi : (12:ℝ) < ‖z‖ := by linarith only [lt_of_not_ge hz]
  filter_upwards [(continuous_snd.norm.continuousAt (x := (q,z))).eventually_const_lt hi]
    with y hy
  exact localKernel_large _ hy.le

abbrev Input := ℝ × ℝ × Point 2

def suitable : Set Input := Icc (0:ℝ) 64 ×ˢ Icc (1/64:ℝ) 64 ×ˢ closedBall 0 (1/100)

def form (v : Input) (p : Point 2) :=
  v.1 * v.2.1^3 * localKernel v.2.2 (v.2.1 • p)

variable {v : Input} {p : Point 2}

theorem form_smooth (hv : v ∈ suitable) (p : Point 2) :
    ContDiffAt ℝ 1 (Function.uncurry form) (v,p) := by
  have hc : ContDiff ℝ 1 (fun t : Input × Point 2 => (t.1.2.2,t.1.2.1 • t.2)) := by
    fun_prop
  have hs := localKernel_smooth (q := v.2.2)
    (by simpa only [mem_closedBall,dist_zero_right] using hv.2.2) (v.2.1 • p)
  have h : ContDiff ℝ 1 (fun t : Input × Point 2 => t.1.1*t.1.2.1^3) := by fun_prop
  have hh := ContDiffAt.comp (g := Function.uncurry localKernel) (v,p) hs hc.contDiffAt
  exact h.contDiffAt.mul hh

theorem form_zero (hv : v ∈ suitable) (hp : 768 ≤ ‖p‖) : form v p = 0 := by
  have hd := hv.2.1.1
  have he : 12 ≤ ‖v.2.1 • p‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by linarith only [hd])]
    linarith only [mul_le_mul hd hp (by norm_num) (by linarith only [hd])]
  rw [form,localKernel_large _ he,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion
end
