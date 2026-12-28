module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Definition
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp

/-! Real split coordinates for the radial expansion. Each coordinate
is one fourth of the logarithm of the odds of the cross ratio. This
choice builds the factors of four into ordinary derivatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing

open Real

def root (t : ℝ) : ℝ := √(1 + exp (4 * t))

theorem root_one (t : ℝ) : 1 < root t := by
  rw [root, Real.lt_sqrt zero_le_one, one_pow]
  exact lt_add_of_pos_right _ (exp_pos _)

theorem root_sq (t : ℝ) : root t ^ 2 = 1 + exp (4 * t) :=
  Real.sq_sqrt (by positivity)

theorem root_pos (t : ℝ) : 0 < root t := zero_lt_one.trans (root_one t)

/-- The inverse branch inside the unit disk. -/
def radius (t : ℝ) : ℝ := (root t - 1) / (root t + 1)

theorem radius_mem (t : ℝ) : radius t ∈ Set.Ioo (0 : ℝ) 1 := by
  have h := root_one t
  exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith : 0 < root t + 1)).2
    (by linarith)⟩

theorem radius_zero : radius 0 = 3 - 2 * √2 := by
  have h : root 0 = √2 := by norm_num [root]
  rw [radius, h, div_eq_iff (by positivity)]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem odds (t : ℝ) : 4 * radius t / (1 - radius t) ^ 2 = exp (4 * t) := by
  have h := root_pos t
  have he : 1 - radius t = 2 / (root t + 1) := by
    unfold radius
    field_simp
    ring
  rw [he, radius]
  field_simp
  nlinarith [root_sq t]

/-- Half of the normalized radial logarithm. -/
def phase (t : ℝ) : ℝ := (log (radius t) - log (radius 0)) / 2

@[simp] theorem phase_zero : phase 0 = 0 := by simp [phase]

/-- The logarithmic slope normalized to have value one at zero. -/
def speed (t : ℝ) : ℝ := √2 / root t

@[simp] theorem speed_zero : speed 0 = 1 := by
  have h : root 0 = √2 := by norm_num [root]
  rw [speed, h, div_self (by positivity)]

/-- Normalized contribution from one coordinate of a Fourier mode. -/
def leg (Δ X t : ℝ) : ℝ := exp (X * phase t - 2 * Δ * t)

@[simp] theorem leg_zero (Δ X : ℝ) : leg Δ X 0 = 1 := by simp [leg]

theorem root_smooth (n : ℕ) : ContDiff ℝ n root :=
  ContDiff.sqrt (by fun_prop) fun _ => by positivity

theorem phase_smooth (n : ℕ) : ContDiff ℝ n phase := by
  have hr : ContDiff ℝ n radius :=
    ((root_smooth n).sub contDiff_const).div ((root_smooth n).add contDiff_const)
      fun t => (add_pos (root_pos t) zero_lt_one).ne'
  exact ((hr.log fun t => (radius_mem t).1.ne').sub contDiff_const).div_const _

theorem speed_smooth (n : ℕ) : ContDiff ℝ n speed :=
  contDiff_const.div (root_smooth n) fun t => (root_pos t).ne'

theorem leg_smooth (Δ X : ℝ) (n : ℕ) : ContDiff ℝ n (leg Δ X) :=
  ((contDiff_const.mul (phase_smooth n)).sub (contDiff_const.mul contDiff_id)).exp

theorem root_deriv (t : ℝ) : HasDerivAt root (2 * exp (4 * t) / root t) t := by
  have h := (((hasDerivAt_const_mul (x := t) (4 : ℝ)).exp).const_add 1).sqrt (by positivity)
  convert! h using 1
  unfold root
  ring

theorem phase_deriv (t : ℝ) : HasDerivAt phase (√2 * speed t) t := by
  have hp := root_pos t
  have hm := sub_pos.mpr (root_one t)
  have h := ((((root_deriv t).sub_const 1).fun_div ((root_deriv t).add_const 1)
    (by positivity)).log (radius_mem t).1.ne').sub_const (log (radius 0))
  convert! h.div_const 2 using 1
  unfold speed
  field_simp
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith [root_sq t]

theorem speed_deriv : deriv speed = fun t => speed t * (speed t * speed t) - 2 * speed t := by
  funext t
  have hp := root_pos t
  have h := (hasDerivAt_const t (√2)).fun_div (root_deriv t) hp.ne'
  change deriv (fun s => √2 / root s) t = _
  rw [h.deriv, speed]
  field_simp
  rw [root_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

theorem leg_deriv (Δ X : ℝ) :
    deriv (leg Δ X) = fun t => -2 * Δ * leg Δ X t + √2 * X * (speed t * leg Δ X t) := by
  funext t
  have h := (((phase_deriv t).const_mul X).sub (hasDerivAt_const_mul (2 * Δ))).exp
  simp only [Pi.sub_apply] at h
  unfold leg
  rw [h.deriv]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing
