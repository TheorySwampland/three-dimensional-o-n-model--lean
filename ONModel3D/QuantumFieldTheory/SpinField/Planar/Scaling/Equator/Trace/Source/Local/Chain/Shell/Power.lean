module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Shell.Average

/-! The exponential annulus error absorbs every fixed power
of the reciprocal pitch, including the growth of the physical
support and the four derivative bounds for the matrix test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed (Observable)
open Stress.Fixed.Construction
open Mesh Posterior
open Mesh.Chain (Jet Label translation)
open Selection.Observation.Estimate.Ward.Detector (marks picked translate_change)
open Response (mesh)

open Mesh.Root (Nets Trim)
open Response.Flux (Flat field)
open Response.Root (Contains localTable anchor_error)
open Selection.Observation.Estimate.Discrete.Common
open Stress (position)

namespace Shell

open Response
open Selection.Observation.Estimate.Discrete.Change
open Filter
open scoped Topology

variable {ν : Grid.Law} {α κ A D β P : ℝ} {k m : ℕ}

variable {C d u h : ℝ}

private theorem polynomial (W : Grid.Window) (k m : ℕ) (hC : 0 < C)
    (hh : 0 < h) (hs : h ≤ 1) (hd : 0 < d) (hd' : d ≤ h⁻¹) (hu : h ≤ u) (β M : ℝ) :
    price W k m d h (C * u ^ (-13 : ℝ)) β M ≤
      (2 * Rigid.constant (rate W k) (budget W k) m * C * 501 ^ 6 *
        (Grid.Net.capacity k * 125 + 2*m) ^ 9) *
        h⁻¹ ^ (76 + 4*m) * Real.exp (-(Rigid.decay β * M)) := by
  have hv := hh.trans_le hu
  have h₁ : 1 ≤ h⁻¹ := (one_le_inv₀ hh).mpr hs
  have hr : Price.span d ≤ 501 * h⁻¹ := by
    unfold Price.span
    linarith only [hd',h₁]
  have hc := Grid.Net.capacity_pos k
  have ht : Grid.Net.capacity k * (d+4)^3 + 2*m ≤
      (Grid.Net.capacity k * 125 + 2*m) * (h⁻¹)^3 := by
    rw [add_mul]
    refine add_le_add ?_ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h₁))
    rw [mul_assoc, show (125:ℝ) = 5^3 by norm_num, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by linarith only [h₁,hd']) 3) hc.le
  have hu' : u ^ (-13 : ℝ) ≤ h⁻¹ ^ 13 := by
    rw [Real.rpow_neg hv.le, Real.rpow_ofNat, ← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr hv.le) (inv_anti₀ hh hu) 13
  have hs' := Price.span_one hd
  have hc' := Rigid.constant_pos (rate W k) (budget W k) m
  unfold price
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul
        (mul_le_mul
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu' hC.le)
            (by positivity)) (pow_le_pow_left₀ (zero_le_one.trans hs') hr 6)
            (by positivity) (by positivity))
        (pow_le_pow_left₀ (by positivity) ht 9) (by positivity) (by positivity))
      (by positivity)) (Real.exp_pos _).le).trans_eq ?_
  ring

private theorem tail (hA : 1 < A) (hβ : 0 < β) (hC : 0 < C) (q j : ℕ) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), C * h⁻¹ ^ q * Real.exp (-(Rigid.decay β * depth A h)) ≤ h ^ j := by
  filter_upwards [Coarse.positive, Coarse.tail hA (Rigid.decay_pos hβ) (↑(q+j : ℕ)),
    Coarse.tendsto_spacing.eventually_le_const (inv_pos.mpr hC)] with h hh he hc
  rw [Real.rpow_neg hh.le, Real.rpow_natCast, ← inv_pow] at he
  have h₀ := (mul_le_mul_of_nonneg_left (he.trans hc) hC.le).trans_eq (mul_inv_cancel₀ hC.ne')
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_left (pow_nonneg hh.le j) h₀)
  rw [pow_add]
  field_simp
  rw [← mul_pow, one_div, inv_mul_cancel₀ hh.ne', one_pow]

theorem price_le (W : Grid.Window) (k m : ℕ) (hA : 1 < A)
    (hβ : 0 < β) (hC : 0 < C) (j : ℕ) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ {d u : ℝ}, 0 < d → d ≤ h⁻¹ → h ≤ u →
      price W k m d h (C * u ^ (-13 : ℝ)) β (depth A h) ≤ h ^ j := by
  have hc := Grid.Net.capacity_pos k
  have ht := Rigid.constant_pos (rate W k) (budget W k) m
  filter_upwards [Coarse.positive, Coarse.small, tail hA hβ (by positivity :
      0 < 2 * Rigid.constant (rate W k) (budget W k) m * C * 501 ^ 6 *
        (Grid.Net.capacity k * 125 + 2*m) ^ 9) (76 + 4*m) j]
    with h hh hs htail d u hd hd' hu
  exact (polynomial W k m hC hh hs hd hd' hu β _).trans htail

end Shell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External
end
