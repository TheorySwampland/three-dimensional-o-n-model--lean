module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Gate.Estimate
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A compact family of scalar functions represents the
normalized chord gate near the centre of each angular patch.
The denominator is only modified outside that neighbourhood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Gate

open Filter Set Real Motion
open QFTInfra.Foundation (Point)
open scoped Topology ContDiff

abbrev Coefficient := Point 2 × ℝ
abbrev Fixed := Coefficient × Coefficient × Coefficient × ℝ
abbrev Variable := Point 2 × Point 2 × ℝ × ℝ
abbrev Data := Fixed × Variable

def polynomial (a : Coefficient) (v : Point 2) :=
  1 + (a.1 ⬝ᵥ v) + a.2 * quadratic v

def safe (s : ℝ) := 1 + smoothTransition (32*s - 1) * (s-1)

theorem safe_pos (s : ℝ) : 0 < safe s := by
  by_cases hs : 32*s-1 ≤ 0
  · simp [safe,smoothTransition.zero_of_nonpos hs]
  have hv := smoothTransition.le_one (32*s-1)
  have hh := smoothTransition.nonneg (32*s-1)
  unfold safe
  rcases le_total 1 s with h|h
  · exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg hh (sub_nonneg.mpr h))
  linarith only [mul_le_mul_of_nonpos_right hv (sub_nonpos.mpr h),hs]

theorem safe_eq {s : ℝ} (hs : 1/16 ≤ s) : safe s = s := by
  rw [safe,smoothTransition.one_of_one_le (by linarith only [hs])]
  ring

def displacement (a : Data) (v : Point 2) :=
  polynomial a.1.1 v • (a.2.1 + (a.1.2.2.2*a.2.2.2.1) • v) +
    (polynomial a.1.2.2.1 v - 1) • a.2.2.1

def denom (a : Data) (v : Point 2) :=
  (polynomial a.1.1 v * a.2.2.2.1)^2 + quadratic (displacement a v)

def model (a : Data) (v : Point 2) :=
  smoothTransition (a.2.2.2.2 * polynomial a.1.2.1 v / safe (denom a v) - 1)

theorem smooth_denom : ContDiff ℝ ∞ (Function.uncurry denom) := by
  have hv : ContDiff ℝ ∞ (Function.uncurry displacement) := by
    change ContDiff ℝ ∞ (fun p : Data × Point 2 => displacement p.1 p.2)
    simp only [displacement,polynomial,quadratic_dot,dotProduct]
    fun_prop
  have hq : ContDiff ℝ ∞ quadratic := Equator.Quiet.Sphere.smooth_radius.div_const _
  have hg : ContDiff ℝ ∞ (fun a : Data × Point 2 =>
      (polynomial a.1.1.1 a.2 * a.1.2.2.2.1)^2) := by
    simp only [polynomial,quadratic_dot,dotProduct]
    fun_prop
  exact hg.add (hq.comp hv)

theorem smooth : ContDiff ℝ ∞ (Function.uncurry model) := by
  have hs : ContDiff ℝ ∞ safe := contDiff_const.add
    ((smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      (contDiff_id.sub contDiff_const))
  have hn : ContDiff ℝ ∞ (fun a : Data × Point 2 =>
      a.1.2.2.2.2 * polynomial a.1.1.2.1 a.2) := by
    simp only [polynomial,quadratic_dot,dotProduct]
    fun_prop
  exact smoothTransition.contDiff.comp
    ((hn.div (hs.comp smooth_denom) (fun _ => (safe_pos _).ne')).sub contDiff_const)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Gate
end
