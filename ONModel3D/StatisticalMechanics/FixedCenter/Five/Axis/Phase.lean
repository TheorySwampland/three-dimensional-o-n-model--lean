module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Axis.Model
import Mathlib.Tactic.LinearCombination

/-! Under the field on the first plane, the second plane has a free common phase.
A quarter-turn kills its second harmonic and a half-turn kills its first. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Axis

open MeasureTheory LeeYang Real
open LayerBridge.Capacity (turn_other mean_neg)
open Split (four)

variable {V E : Type}

theorem left_phase (d : V → ℝ) (t : ℝ) (σ : V → Spin 4) (i : V) :
    left d (twist 2 3 t σ) i = left d σ i := by
  simp only [left, Moderate.planar, twist, turn_other axes.ac axes.ad,
    turn_other axes.bc axes.bd]

theorem right_phase (d : V → ℝ) (t : ℝ) (σ : V → Spin 4) (i : V) :
    right d (twist 2 3 t σ) i = right d σ i := by
  simp only [right_eq_sub, Pi.sub_apply, left_phase]

theorem cross_half (d : V → ℝ) (σ : V → Spin 4) (i : V) :
    cross d (twist 2 3 π σ) i = - cross d σ i := by
  rw [cross, (twist_pair axes.cd _ _ _).1, (twist_pair axes.cd _ _ _).2]
  simp only [cross, twist, turn_other axes.ac axes.ad, turn_other axes.bc axes.bd, cos_pi, sin_pi]
  ring

theorem harmonic_quarter (d : V → ℝ) (σ : V → Spin 4) (i : V) :
    harmonic d (twist 2 3 (π/2) σ) i = - harmonic d σ i := by
  rw [harmonic, left_phase, right_phase, cross, (twist_pair axes.cd _ _ _).1,
    (twist_pair axes.cd _ _ _).2]
  simp only [harmonic, left, right, Moderate.planar, cross, twist, turn_other axes.ac axes.ad,
    turn_other axes.bc axes.bd, cos_pi_div_two, sin_pi_div_two]
  ring

/-- Expansion in the three real phase modes of the second plane. -/
theorem harmonic_swing (d : V → ℝ) (t : ℝ) (σ : V → Spin 4) (i : V) :
    harmonic d (swing t σ) i =
      (cos t * sin t) ^ 2 * four (left d σ i) (right d σ i) +
      (1 - 2 * (cos t * sin t) ^ 2) * harmonic d σ i +
      (2 * cos t * sin t * (cos t ^ 2 - sin t ^ 2)) *
        ((left d σ i - right d σ i) * cross d σ i) := by
  rw [harmonic, cross_swing, left_swing, right_swing, four, harmonic]
  have h : (sin t ^ 2 + cos t ^ 2) ^ 2 = 1 := by rw [sin_sq_add_cos_sq, one_pow]
  linear_combination (2 * cross d σ i ^ 2 - left d σ i * right d σ i) * h

variable [Fintype V]

/-- Sum of the mixed fourth harmonics over the vertices. -/
def mixed (d : V → ℝ) (σ : V → Spin 4) : ℝ := ∑ i, harmonic d σ i

/-- Sum of their radial phase averages, with the angle factor removed. -/
def radial (d : V → ℝ) (σ : V → Spin 4) : ℝ :=
  ∑ i, four (left d σ i) (right d σ i)

def oddPart (d : V → ℝ) (σ : V → Spin 4) : ℝ :=
  ∑ i, (left d σ i - right d σ i) * cross d σ i

theorem continuous_mixed (d : V → ℝ) : Continuous (mixed d) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_harmonic d)

theorem continuous_radial (d : V → ℝ) : Continuous (radial d) := by
  have h1 := continuous_left d
  have h2 := continuous_right d
  unfold radial four
  fun_prop

theorem continuous_oddPart (d : V → ℝ) : Continuous (oddPart d) := by
  have h1 := continuous_left d
  have h2 := continuous_right d
  have h3 := continuous_cross d
  unfold oddPart
  fun_prop

theorem mixed_swing (d : V → ℝ) (t : ℝ) (σ : V → Spin 4) :
    mixed d (swing t σ) =
      (cos t * sin t) ^ 2 * radial d σ +
      (1 - 2 * (cos t * sin t) ^ 2) * mixed d σ +
      (2 * cos t * sin t * (cos t ^ 2 - sin t ^ 2)) * oddPart d σ := by
  simp only [mixed, radial, oddPart, harmonic_swing, Finset.sum_add_distrib, Finset.mul_sum]

namespace Model

variable [Fintype E] (G : Model V E)

theorem mean_mixed_zero : mean (G.action 0) (mixed G.d) = 0 := by
  have h := G.mean_phase (π/2) (mixed G.d)
  have h1 (σ : V → Spin 4) : mixed G.d (twist 2 3 (π/2) σ) = - mixed G.d σ := by
    simp only [mixed, harmonic_quarter, Finset.sum_neg_distrib]
  simp only [h1, mean_neg] at h
  linarith

theorem mean_odd_zero : mean (G.action 0) (oddPart G.d) = 0 := by
  have h := G.mean_phase π (oddPart G.d)
  have h1 (σ : V → Spin 4) : oddPart G.d (twist 2 3 π σ) = - oddPart G.d σ := by
    simp only [oddPart, cross_half, left_phase, right_phase, mul_neg, Finset.sum_neg_distrib]
  simp only [h1, mean_neg] at h
  linarith

theorem mean_mixed_eq (t : ℝ) :
    mean (G.action t) (mixed G.d) = (cos t * sin t) ^ 2 * mean (G.action 0) (radial G.d) := by
  rw [G.mean_angle]
  simp only [mixed_swing]
  have hr := (continuous_radial G.d).const_mul ((cos t * sin t) ^ 2)
  have hm := (continuous_mixed G.d).const_mul (1 - 2 * (cos t * sin t) ^ 2)
  have ho := (continuous_oddPart G.d).const_mul (2 * cos t * sin t * (cos t ^ 2 - sin t ^ 2))
  have hrm := hr.add hm
  simp only [Pi.add_def] at hrm
  rw [LayerBridge.Capacity.mean_add _ hrm ho (G.continuous_action _),
    LayerBridge.Capacity.mean_add _ hr hm (G.continuous_action _)]
  simp only [LayerBridge.Capacity.mean_const_mul, G.mean_mixed_zero, G.mean_odd_zero,
    mul_zero, add_zero]

end Model

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Axis
end
