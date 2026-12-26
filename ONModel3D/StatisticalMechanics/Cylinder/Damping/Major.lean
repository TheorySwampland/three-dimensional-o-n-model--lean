module

public import ONModel3D.StatisticalMechanics.Cylinder.Damping.Band
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! A geometric majorant for the integral over each radial band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Damping

open MeasureTheory Real

variable {N : ℕ+} {R c : ℝ}

def major (N : ℕ+) (c : ℝ) (n : ℕ) : ℝ :=
  2^N.val * ((n:ℝ)+1)^(N.val-1) * exp (-c)^n

theorem major_pos (N : ℕ+) (c : ℝ) (n : ℕ) : 0 < major N c n := by
  unfold major
  positivity

theorem major_summable (N : ℕ+) (hc : 0 < c) : Summable (major N c) := by
  have hu : ‖exp (-c)‖ < 1 := by
    rw [norm_of_nonneg (exp_pos _).le,exp_lt_one_iff]
    exact neg_neg_of_pos hc
  have hs := summable_pow_mul_geometric_of_norm_lt_one (N.val-1) hu
  have ht := ((summable_nat_add_iff 1).mpr hs).mul_left ((2:ℝ)^N.val / exp (-c))
  refine ht.congr fun n => ?_
  rw [major,Nat.cast_add,Nat.cast_one,pow_succ]
  field_simp

def gaussian (c R : ℝ) (x : Spin N) : ℝ := exp (-c * radius R x ^ 2)

theorem integrable_gaussian (N : ℕ+) (c R : ℝ) :
    Integrable (gaussian c R) (sphereLaw N) :=
  (continuous_const.mul ((continuous_radius N R).pow 2)).rexp.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem band_pointwise (hc : 0 < c) (hR : 0 < R) (n : ℕ) (x : Spin N)
    (hx : x ∈ band N R n) : gaussian c R x ≤ exp (-c)^n := by
  have hr := radius_nonneg hR x
  have hn : (n:ℝ) ≤ radius R x := by
    rw [← show ⌊radius R x⌋₊ = n from hx]
    exact Nat.floor_le hr
  have hs : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
  rw [gaussian,← exp_natCast_mul,exp_le_exp,mul_comm (n:ℝ)]
  exact mul_le_mul_of_nonpos_left (hs.trans ((sq_le_sq₀ (Nat.cast_nonneg n) hr).mpr hn))
    (neg_nonpos.mpr hc.le)

theorem band_integral (N : ℕ+) (hc : 0 < c) (hR : 0 < R) (n : ℕ) :
    R^(N.val-1) * (∫ x in band N R n, gaussian c R x ∂sphereLaw N) ≤ major N c n := by
  have h := setIntegral_mono_on (integrable_gaussian N c R).integrableOn
    (integrable_const (exp (-c)^n)).integrableOn (measurable_band N R n)
    (band_pointwise hc hR n)
  rw [setIntegral_const,smul_eq_mul] at h
  refine (mul_le_mul_of_nonneg_left h (pow_nonneg hR.le _)).trans ?_
  rw [← mul_assoc,major]
  exact mul_le_mul_of_nonneg_right (band_le N hR n) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Damping
end
