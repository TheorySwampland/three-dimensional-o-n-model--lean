module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Spot.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Definition
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Positivity

/-! Normalize the displaced shrinking kernel to an exact probability density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Spot

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut_mem cut_one)
open Source.Motion (D D_pos)
open Source.Lattice (chartDecay chartDecay_pos Window)
open QFTInfra.Foundation (Point radius)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Frame} {w : Window}
    {s t E B C R d h : ℝ} {x y c : Point 2}

variable {i k : Site}


open Equator.Quiet.Profile.Insertion (kernel kernel_zero kernel_smooth)
open Source.Insertion (kernel_nonneg kernel_unit)

def density (h t : ℝ) (c y : Point 2) := ((exp t)^3)⁻¹ * sensor h t c y

theorem density_nonneg (hh : 0 < h) (t : ℝ) (c y : Point 2) :
    0 ≤ density h t c y := mul_nonneg (by positivity) (kernel_nonneg hh _)

theorem density_one (hh : 0 < h) (t : ℝ) (c : Point 2) :
    (∫ y, density h t c y) = 1 := by
  have he := integral_add_right_eq_self (μ := volume)
    (fun y : Point 2 => kernel h ((exp t)⁻¹ • y)) c
  simp only [density,sensor,integral_const_mul,exp_neg]
  rw [he,Measure.integral_comp_inv_smul_of_nonneg _ _ (exp_pos t).le,
    show Module.finrank ℝ (Point 2) = 3 by simp [Point],kernel_unit hh,smul_eq_mul,mul_one,
    inv_mul_cancel₀ (pow_pos (exp_pos _) 3).ne']

theorem density_integrable (hh : 0 < h) (t : ℝ) (c : Point 2) :
    Integrable (density h t c) := by
  by_contra hn
  exact one_ne_zero ((density_one hh t c).symm.trans (integral_undef hn))

theorem density_near (hh : 0 < h) (hu : sensor h t c y ≠ 0) : ‖move t c y‖ ≤ h :=
  le_of_not_gt fun he => hu (kernel_zero hh he.le)

theorem average {f g : Point 2 → ℝ} {a : ℝ} (hf : Integrable f) (hg : Integrable g)
    (h₁ : (∫ x, f x) = 1) (hc : ∀ x, |g x-f x*a| ≤ f x*C) :
    |(∫ x, g x)-a| ≤ C := by
  have he (v : ℝ) : (∫ x, f x*v) = v := by rw [integral_mul_const,h₁,one_mul]
  have ha := integral_mono ((hg.sub (hf.mul_const a)).abs) (hf.mul_const C) hc
  rw [he] at ha
  rw [← he a,← integral_sub hg (hf.mul_const a)]
  exact (abs_integral_le_integral_abs ..).trans ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Spot
end
