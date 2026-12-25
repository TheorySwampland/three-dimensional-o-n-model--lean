module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Linear
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.SecondDifference
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! The size and the support of the Laplace windows, and their response to a
source near the origin, non-gaussianity/summable/interval.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio

open Finset MeasureTheory
open Duration (Window window windowed two spread)
open QuantumFieldTheory.SpinField.Critical.Charge (coord continuous_coord)
open QuantumFieldTheory.SpinField.Critical (mem_box_norm)
open QuantumFieldTheory.SpinField.OrderedPhase.Flat (curvature curvature_nonneg second_difference_le)
open QFTInfra.Foundation (Point)
open scoped ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

/-- The profile of the cutoff, equal to one half in the unit ball. -/
def profile (y : Point 2) : ℝ := Real.smoothTransition ((4 - ∑ k, y k ^ 2) / 3) / 2

theorem profile_compact : HasCompactSupport profile := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Point 2) 2) fun y hy => ?_
  rw [mem_closedBall_zero_iff, not_le] at hy
  have h1 : ∃ k, 2 < |y k| := by
    by_contra h
    push Not at h
    exact not_le.mpr hy ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr h)
  obtain ⟨k, hk⟩ := h1
  have h2 := single_le_sum (f := fun k => y k ^ 2) (fun k _ => sq_nonneg (y k)) (mem_univ k)
  have h3 : 4 < y k ^ 2 := by rw [← sq_abs]; nlinarith
  rw [profile, Real.smoothTransition.zero_of_nonpos (by linarith), zero_div]

theorem profile_smooth : ContDiff ℝ (⊤ : ℕ∞) profile :=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.sub
    (ContDiff.sum fun k _ => by fun_prop)).div_const 3)).div_const 2

/-- The profile as a test function. -/
def bump : SchwartzMap (Point 2) ℝ := profile_compact.toSchwartzMap profile_smooth

theorem bump_apply (y : Point 2) : bump y = profile y := rfl

theorem cutoff_eq (l : ℕ) (x : Site) :
    Radial.cutoff (2 ^ l) x / 2 = bump fun k => (x k : ℝ) / 2 ^ l := by
  rw [bump_apply, profile, Radial.cutoff, Radial.square, sum_div]
  simp only [div_pow]

/-- The Laplacian of the cutoff has the size of a second derivative. -/
theorem abs_lap_le (l : ℕ) (x : Site) :
    |Radial.lap (fun y => Radial.cutoff (2 ^ l) y / 2) x| ≤ 3 * curvature bump / 4 ^ l := by
  rw [Radial.lap]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm (k : Fin 3) : |(Radial.cutoff (2 ^ l) x / 2 -
      Radial.cutoff (2 ^ l) (x + Infrared.step k) / 2) + (Radial.cutoff (2 ^ l) x / 2 -
      Radial.cutoff (2 ^ l) (x - Infrared.step k) / 2)| ≤ curvature bump / 4 ^ l := by
    set y : Point 2 := fun k => (x k : ℝ) / 2 ^ l
    set h : Point 2 := Pi.single k ((2 ^ l)⁻¹)
    have h1 : (fun m => ((x + Infrared.step k) m : ℝ) / 2 ^ l) = y + h := by
      ext m
      by_cases hm : m = k
      · subst m; simp [y, h, Infrared.step, add_div]
      · simp [y, h, Infrared.step, hm]
    have h2 : (fun m => ((x - Infrared.step k) m : ℝ) / 2 ^ l) = y + h - h - h := by
      ext m
      by_cases hm : m = k
      · subst m; simp [y, h, Infrared.step, sub_div]
      · simp [y, h, Infrared.step, hm]
    have h3 := second_difference_le bump h (y + h)
    have h4 : ‖h‖ ^ 2 = ((4:ℝ) ^ l)⁻¹ := by
      rw [Pi.norm_single, Real.norm_of_nonneg (by positivity), inv_pow, ← pow_mul, mul_comm,
        pow_mul]
      norm_num
    rw [h4, add_sub_cancel_right] at h3
    rw [cutoff_eq, cutoff_eq, cutoff_eq, h1, h2, add_sub_cancel_right, div_eq_mul_inv]
    refine (le_of_eq ?_).trans h3
    rw [← abs_neg]
    congr 1
    ring
  refine (sum_le_sum fun k _ => hterm k).trans ?_
  simp [mul_div_assoc]

theorem wave_apply (l : ℕ) (x : Site) : wave l x = if x ∈ box (2 ^ (l + 2)) then
    Radial.lap (fun y => Radial.cutoff (2 ^ l) y / 2) x else 0 := by
  classical
  simp [wave, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem abs_wave_le (l : ℕ) (x : Site) : |wave l x| ≤ 3 * curvature bump / 4 ^ l := by
  rw [wave_apply]
  split_ifs
  · exact abs_lap_le l x
  · simpa using div_nonneg (mul_nonneg (by norm_num) (curvature_nonneg _)) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio
end
