module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Count.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Smooth
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Charged predictions in the actual smooth magnetic unit.
The magnetic growth exponent is strictly below three quarters,
independently of the rate used in the primitive. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Count

open NonGaussian Set Real
open Threshold (axial axial_pos)
open Window.Ramp.Budget.Plan.Scale (State leg leg_sq)
open Selection.Observation.Estimate.Single (gain)

variable {ν : State} {u v R : ℝ}

private theorem compare_amp (hν : IsFreeBoundaryState betaChi ν) :
    ∃ K > (0:ℝ), ∀ t, axial ν (Profile.width t) ≤ K * amp ν t ^ 2 := by
  obtain ⟨D,_,hd⟩ := smooth_bump hν
  refine ⟨2*exp D,by positivity,fun t => ?_⟩
  have h₁ : exp (level ν t) = axial ν (Profile.width t)/2 :=
    exp_log (half_pos (axial_pos hν _))
  have h₂ : amp ν t^2 = exp (smooth ν bump t) := by
    rw [amp,← exp_natCast_mul]
    congr 1
    push_cast
    ring
  have he : exp (level ν t) ≤ exp D * exp (smooth ν bump t) := by
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith only [(abs_le.mp (hd t)).1])
  rw [h₁,← h₂] at he
  linarith only [he]

theorem outer_leg (hν : IsFreeBoundaryState betaChi ν) :
    ∃ β ∈ Ioo (1/2:ℝ) (3/4), ∃ K > (0:ℝ), ∀ t ≥ (0:ℝ), ∀ v ∈ Ioc (0:ℝ) 1,
      1 ≤ v*exp t → leg ν ⌊v*exp t⌋₊ ≤ K * amp ν t * v^(-β) := by
  obtain ⟨η,hg⟩ := Rigid.Growth.of_twist hν Current.bounded_twist
  obtain ⟨_,C,_,hC,h⟩ := hg.powers
  obtain ⟨D,hD,hd⟩ := compare_amp hν
  let p := 3/2-η
  have hp : 0 < p := by unfold p; linarith only [hg.small]
  have hK : 0 < C*4^p*D := by positivity
  refine ⟨p/2,⟨by unfold p; linarith only [hg.small],by unfold p; linarith only [hg.gap]⟩,
    √(C*4^p*D),sqrt_pos.mpr hK,?_⟩
  intro t ht v hv hlarge
  let n := ⌊v*exp t⌋₊
  have hn : 1 ≤ n := Nat.le_floor (by simpa using hlarge)
  have hw : n ≤ Profile.width t := Nat.floor_le_of_le
    ((mul_le_of_le_one_left (exp_pos t).le hv.2).trans (Nat.le_ceil _))
  have h₀ := hv.1
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hr : (Profile.width t:ℝ)/n ≤ 4/v := by
    have h₁ : v*exp t/2 < n := Nat.div_two_lt_floor hlarge
    have h₂ : (Profile.width t:ℝ) ≤ 2*exp t := by
      unfold Profile.width
      linarith only [Nat.ceil_lt_add_one (exp_pos t).le,one_le_exp ht]
    rw [div_le_div_iff₀ hn' h₀]
    linarith only [h₁,mul_le_mul_of_nonneg_right h₂ h₀.le]
  have h₃ : ((Profile.width t:ℝ)/n)^p ≤ 4^p * (v^(-(p/2)))^2 := by
    refine (rpow_le_rpow (by positivity) hr hp.le).trans_eq ?_
    rw [div_rpow (by norm_num) h₀.le,← rpow_mul_natCast h₀.le,
      show -(p/2)*((2:ℕ):ℝ) = -p by push_cast; ring,rpow_neg h₀.le,div_eq_mul_inv]
  have ha := amp_pos ν t
  apply le_of_sq_le_sq _ (by positivity)
  rw [leg_sq hν,mul_pow,mul_pow,sq_sqrt hK.le]
  exact (h n _ hn hw).2.trans ((mul_le_mul (mul_le_mul_of_nonneg_left h₃ hC.le) (hd t)
    (axial_pos hν _).le (by positivity)).trans_eq (by ring))

theorem outer_gain (E : Estimate ν) (hR : 0 < R) (hu : 128 ≤ u*R)
    (hv : 0 < v) (hvR : 1 ≤ v*R) (h : 64*(E.c:ℝ)*u ≤ v) :
    E.c*(4096*inner R u) ≤ ⌊v*R⌋₊ ∧
    gain E.α (4096*inner R u) ⌊v*R⌋₊ ≤ 128^E.α * (u/v)^E.α := by
  have hi : 4096*(inner R u:ℝ) ≤ 64*u*R := by linarith only [(inner_bounds hu).2.1]
  have hu' : 0 < u := pos_of_mul_pos_left (by linarith only [hu] : 0 < u*R) hR.le
  constructor
  · apply Nat.le_floor
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg E.c),
      mul_le_mul_of_nonneg_right h hR.le]
  have hn := Nat.div_two_lt_floor hvR
  have hn' : 0 < (⌊v*R⌋₊:ℝ) := (half_pos (mul_pos hv hR)).trans hn
  rw [gain,← mul_rpow (by norm_num) (by positivity)]
  refine rpow_le_rpow (by positivity) ?_ E.test.gain.le
  rw [← mul_div_assoc,div_le_div_iff₀ hn' hv]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hi hv.le,mul_le_mul_of_nonneg_left hn.le hu'.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Count
