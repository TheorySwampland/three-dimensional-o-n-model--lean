module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Resolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! In each comparison the projection onto the smaller window saves a
power even after dividing by the trial amplitude. The second harmonic
pays for the full square-root error with room to spare after thinning. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale

open NonGaussian Threshold Qualification

def leg (ν : State) (s : ℕ) := Real.sqrt (axial ν s)

def trialRadius (r : ℕ) (N α h x : ℝ) := radius r N (x+sigma α h)

def wallRadius (r : ℕ) (N α h x : ℝ) := radius r N (x+h-sigma α h)

variable {ν : State} {α C N h x y : ℝ} {r : ℕ}

theorem leg_pos (hν : IsFreeBoundaryState betaChi ν) (s : ℕ) :
    0 < leg ν s := Real.sqrt_pos.mpr (axial_pos hν _)

theorem leg_sq (hν : IsFreeBoundaryState betaChi ν) (s : ℕ) :
    leg ν s ^ 2 = axial ν s := Real.sq_sqrt (axial_pos hν _).le

theorem Q_power (hν : IsFreeBoundaryState betaChi ν) (hn : 1 < N) (r : ℕ) (x y : ℝ) :
    N^(Q ν r N y - Q ν r N x) = axial ν (radius r N x) / axial ν (radius r N y) := by
  rw [Q_change hν,Real.rpow_logb (zero_lt_one.trans hn) hn.ne'
    (div_pos (axial_pos hν _) (axial_pos hν _))]

theorem D_power (hν : IsFreeBoundaryState betaChi ν) (hn : 1 < N) (r : ℕ) (x y : ℝ) :
    N^(D ν r N y - D ν r N x) =
      amplitude ν (radius r N x) / amplitude ν (radius r N y) := by
  rw [D_change hν,Real.rpow_logb (zero_lt_one.trans hn) hn.ne'
    (div_pos (amplitude_pos hν _) (amplitude_pos hν _))]

theorem Resolution.short (t : Resolution ν α C N h r) (hx : 0 ≤ x)
    (hxy : x ≤ y) (hs : y ≤ x + sigma α h) :
    2 * (D ν r N y - D ν r N x) - (Q ν r N y - Q ν r N x) ≤ 3 * sigma α h := by
  have b := t.increment hx hxy
  linarith only [b.harmonic,b.magnetic,hs,t.reserve,
    mul_nonneg t.growth.pos.le (sub_nonneg.mpr hxy)]

namespace Level

variable (t : Level ν α C N h r x)
include t

theorem read_bound :
    axial ν (trialRadius r N α h x) / axial ν (radius r N x) / omega α h N ^ 2 ≤
      N^(-sigma α h / 4) := by
  rw [trialRadius,← Q_power t.growth.free t.large,omega,← Real.rpow_mul_natCast t.pos.le,
    ← Real.rpow_sub t.pos]
  apply Real.rpow_le_rpow_of_exponent_le t.large.le
  push_cast
  linarith only [(t.increment t.start t.order.1.le).magnetic,t.reserve,
    mul_pos t.growth.pos t.reserve]

theorem full_bound :
    (amplitude ν (wallRadius r N α h x) / amplitude ν (trialRadius r N α h x))^2 *
      (axial ν (trialRadius r N α h x) / axial ν (wallRadius r N α h x)) ≤
        keep α h (Q ν r N) (D ν r N) N x * N^(-(epsilon α*h)/2) := by
  have hl := t.short t.start t.order.1.le le_rfl
  have hw := (t.start.trans t.order.1.le).trans t.order.2.1.le
  have hu := t.short hw t.order.2.2.le (by linarith only)
  rw [trialRadius,wallRadius,← D_power t.growth.free t.large,← Q_power t.growth.free t.large,
    ← Real.rpow_mul_natCast t.pos.le,← Real.rpow_add t.pos,keep,← Real.rpow_add t.pos]
  apply Real.rpow_le_rpow_of_exponent_le t.large.le
  unfold k
  push_cast
  linarith only [hl,hu,sigma_eq α h,t.reserve]

/-- Both coefficients use exactly the same outer amplitude. -/
theorem coefficient {A b B c : ℝ} (hA : 0 < A) (hb : 0 < b) (hB : 0 ≤ B)
    (hu : B ≤ A * leg ν (wallRadius r N α h x) / leg ν (radius r N x))
    (hl : b * omega α h N * leg ν (wallRadius r N α h x) / leg ν (trialRadius r N α h x) ≤ c) :
    (B / c)^2 ≤ (A / b)^2 * N^(-sigma α h / 4) := by
  have hs := leg_pos t.growth.free (radius r N x)
  have hw := leg_pos t.growth.free (wallRadius r N α h x)
  have hy := leg_pos t.growth.free (trialRadius r N α h x)
  have hf := omega_pos t.pos α h
  have he := div_le_div₀ (by positivity) hu (by positivity) hl
  have hc := lt_of_lt_of_le (by positivity) hl
  refine (pow_le_pow_left₀ (div_nonneg hB hc.le) he 2).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left t.read_bound (sq_nonneg (A/b)))
  rw [← leg_sq t.growth.free (trialRadius ..),← leg_sq t.growth.free (radius ..)]
  exact le_of_eq (by field_simp)

theorem full {K E : ℝ} (hK : 0 ≤ K)
    (he : E ≤ K * ((amplitude ν (wallRadius r N α h x) / amplitude ν (trialRadius r N α h x))^2 *
      (axial ν (trialRadius r N α h x) / axial ν (wallRadius r N α h x)))) :
    E ≤ K * keep α h (Q ν r N) (D ν r N) N x * N^(-(epsilon α*h)/2) := by
  rw [mul_assoc]
  exact he.trans (mul_le_mul_of_nonneg_left t.full_bound hK)

end Level

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale
end
