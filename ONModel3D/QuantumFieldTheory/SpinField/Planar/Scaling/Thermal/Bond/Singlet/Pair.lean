module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Singlet.Step
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair

/-! A nonzero overlap with one fixed dipole cannot be lost at a
smaller fixed radius after the spectral threshold has been identified.
The second dipole controls the part above any strict cutoff. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Singlet

open Critical Filter MeasureTheory
open Crossing (Spectrum)
open scoped Topology

variable {Q : FieldLaw 2} {μ : Spectrum} {Δ e r t b : ℝ}

theorem cauchy (d : Radial Q Δ μ) (ht : 0 < t) (ht' : t < 1) (hr : 0 < r) (hr' : r < 1) :
    overlap μ t r ≤ Real.sqrt (weight μ (r^2)) := by
  have hi {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
      Integrable (fun x => (s ^ x.1)^2) (μ .singlet) := by
    simpa only [Real.mul_rpow hs.le hs.le,sq] using
      d.resolution.axis_integrable (mul_pos hs hs)
        ((mul_le_of_le_one_right hs.le hs'.le).trans_lt hs') .singlet
  have hh := (le_abs_self _).trans (OrderedPhase.Wick.abs_integral_mul_le_sqrt
    (f := fun x : ℝ × ℕ => r ^ x.1) (g := fun x => t ^ x.1) (hi hr hr') (hi ht ht'))
  have he : weight μ (t*r) ≤ Real.sqrt (weight μ (r^2)) * Real.sqrt (weight μ (t^2)) := by
    rw [mul_comm t]
    simpa only [weight,sq,Real.mul_rpow hr.le ht.le,Real.mul_rpow ht.le ht.le,
      Real.mul_rpow hr.le hr.le] using hh
  by_cases h : 0 < Real.sqrt (weight μ (t ^ 2))
  · exact (div_le_iff₀ h).mpr he
  rw [overlap,le_antisymm (not_lt.mp h) (Real.sqrt_nonneg _),div_zero]
  exact Real.sqrt_nonneg _

private theorem point (ht : 0 < t) (hr : 0 < r) (hr' : r ≤ 1/2) (hb : e < b)
    {x : ℝ} (hx : e ≤ x) :
    (2*r)^b * ((t*(1/4))^x - (1/2:ℝ)^b * (t*(1/2))^x) ≤
      ((1/2:ℝ)^e - (1/2:ℝ)^b) * (t*r)^x := by
  have h₀ : 0 < t * (1/2) := by positivity
  have h₁ : 0 < 2*r := by positivity
  have hk := Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0:ℝ) < 1/2) (by norm_num) hb
  have hh : (2*r)^b * ((1/2:ℝ)^x - (1/2:ℝ)^b) ≤
      (2*r)^x * ((1/2:ℝ)^e - (1/2:ℝ)^b) := by
    rcases le_total x b with hl | hl
    · refine mul_le_mul (Real.rpow_le_rpow_of_exponent_ge h₁ (by linarith) hl)
        (sub_le_sub (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hx) le_rfl)
        (sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hl))
        (Real.rpow_pos_of_pos h₁ x).le
    exact (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos h₁ _).le
      (sub_nonpos.mpr (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hl))).trans
        (mul_nonneg (Real.rpow_pos_of_pos h₁ x).le (sub_nonneg.mpr hk.le))
  rw [show t*(1/4) = t*(1/2)*(1/2) by ring,show t*r = t*(1/2)*(2*r) by ring,
    Real.mul_rpow h₀.le (by norm_num),Real.mul_rpow h₀.le h₁.le]
  linarith only [mul_le_mul_of_nonneg_right hh (Real.rpow_pos_of_pos h₀ x).le]

theorem below_cutoff (d : Radial Q Δ μ) (hs : ∀ᵐ x ∂μ .singlet, e ≤ x.1)
    (ht : 0 < t) (ht' : t < 1) (hr : 0 < r) (hr' : r ≤ 1/2) (hb : e < b) :
    (2*r)^b * (overlap μ t (1/4) - (1/2:ℝ)^b * overlap μ t (1/2)) ≤
      ((1/2:ℝ)^e - (1/2:ℝ)^b) * Real.sqrt (weight μ (r^2)) := by
  have hi (s : ℝ) (hs : 0 < s) (hs' : s ≤ 1) :=
    d.resolution.axis_integrable (mul_pos ht hs)
      ((mul_le_of_le_one_right ht.le hs').trans_lt ht') .singlet
  have hr₁ : r < 1 := by linarith only [hr']
  have hk := Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0:ℝ) < 1/2) (by norm_num) hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cauchy d ht ht' hr hr₁) (sub_nonneg.mpr hk.le))
  rw [overlap,overlap,overlap,← mul_div_assoc ((1/2:ℝ)^b),← sub_div,← mul_div_assoc ((2*r)^b),
    ← mul_div_assoc ((1/2:ℝ)^e - (1/2:ℝ)^b)]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  have h₁ := hi (1/4) (by norm_num) (by norm_num)
  have h₂ := hi (1/2) (by norm_num) (by norm_num)
  rw [weight,weight,weight,← integral_const_mul ((1/2:ℝ)^b),← integral_sub h₁ (h₂.const_mul _),
    ← integral_const_mul,← integral_const_mul]
  exact integral_mono_ae ((h₁.sub (h₂.const_mul _)).const_mul _)
    ((hi r hr hr₁.le).const_mul _) (hs.mono fun _ hx => point ht hr hr' hb hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Singlet
