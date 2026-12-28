module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Radius

/-! Powers of the ratio of radii in the Ward error. The root intensity is
the inverse cube of the report spacing. It cancels the three powers
from the combination of the velocity order and the mirror gain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Local

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open ContactGrid QFTInfra.CFT
open Critical.Interaction hiding radius
open NonGaussian
open Mesh


variable {h : ℕ → ℝ} {a δ A C ρ d ε : ℝ}

def width (A t : ℝ) : ℝ := t * depth A t

theorem width_tendsto (hh : ReportScaleBound h a δ) (A : ℝ) :
    Tendsto (fun n => width A (h n)) atTop (𝓝 0) := by
  have ht := hh.tendsto_zero.rpow_const (Or.inr (half_pos (by norm_num : (0:ℝ) < 1)).le)
  rw [Real.zero_rpow (by norm_num : (1 : ℝ) / 2 ≠ 0)] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [hh.absorb (show (0 : ℝ) < 1 from zero_lt_one) A,
    hh.positive, hh.tendsto_log.eventually_ge_atTop 0] with n hn hp hx
  change 0 ≤ Real.log (1 / h n) at hx
  rw [width, depth, Real.norm_of_nonneg (by positivity)]
  rwa [Real.rpow_one] at hn

theorem radius_ratio (hh : ReportScaleBound h a δ)
    (ht : Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop)
    (hC : 0 < C) (hA : 0 ≤ A) (hρ : 0 < ρ) :
    ∀ᶠ n : ℕ in atTop, (reportRadius h C A n : ℝ) / ⌊ρ * n⌋₊ ≤
      (4*C/ρ) * width A (h n) := by
  have hg : Tendsto (fun n : ℕ => ρ * n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hρ
  filter_upwards [hh.radius_upper hC hA ht 1, hg.eventually_ge_atTop 2, hh.positive,
    hh.tendsto_log.eventually_ge_atTop 0] with n hr hn hp hx
  change 0 ≤ Real.log (1 / h n) at hx
  have hlow : ρ * (n:ℝ) / 2 ≤ ⌊ρ * n⌋₊ := by linarith [Nat.lt_floor_add_one (ρ * n)]
  have hpos : 0 < (⌊ρ * n⌋₊ : ℝ) := by linarith
  simp only [one_mul, Nat.cast_one] at hr
  rw [div_le_iff₀ hpos, width, depth]
  refine hr.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hlow (by positivity)))
  apply le_of_eq
  field_simp
  ring

/-- For the quadratic term k is one, for the remainder it is two. -/
def cost (k : ℕ) (A K q t : ℝ) : ℝ :=
  K * t⁻¹ ^ 3 * depth A t ^ q * width A t ^ k

theorem gain_cost {t R : ℝ} (ht : 0 < t) (hD : 0 < depth A t) (hR : 0 < R)
    (C K q : ℝ) {k : ℕ} (he : d + k = 3 + ε) :
    C * (R * width A t) ^ d * cost k A K q t =
      C * R ^ d * K * (t ^ ε * depth A t ^ (q + (3 + ε))) := by
  have hw : 0 < width A t := mul_pos ht hD
  rw [Real.mul_rpow hR.le hw.le, cost]
  calc
    _ = C * R ^ d * K * ((width A t ^ d * width A t ^ k) * t⁻¹ ^ 3 * depth A t ^ q) := by
      ring
    _ = _ := by
      rw [← Real.rpow_natCast (width A t) k, ← Real.rpow_add hw, he, width,
        Real.mul_rpow ht.le hD.le, Real.rpow_add ht, Real.rpow_add hD q,
        show t ^ (3 : ℝ) = t ^ 3 by norm_cast]
      field_simp

theorem tendsto_gain_cost {k : ℕ} (hh : ReportScaleBound h a δ)
    (he : d + k = 3 + ε) (hε : 0 < ε) (A C K q : ℝ) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun n => C * (R * width A (h n)) ^ d * cost k A K q (h n)) atTop (𝓝 0) := by
  have hm := (hh.tendsto_zero.rpow_const (Or.inr (half_pos hε).le))
  rw [Real.zero_rpow (half_pos hε).ne'] at hm
  have ht : Tendsto (fun n => h n ^ ε * depth A (h n) ^ (q + (3 + ε))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hm
    filter_upwards [absorb_depth hh hε A (q + (3 + ε)), hh.positive,
      hh.tendsto_log.eventually_ge_atTop 0] with n hn hp hx
    change 0 ≤ Real.log (1 / h n) at hx
    have hD : 0 < depth A (h n) := Real.rpow_pos_of_pos (by positivity) _
    rwa [Real.norm_of_nonneg (by positivity)]
  have hu := ht.const_mul (C * R ^ d * K)
  rw [mul_zero] at hu
  refine hu.congr' ?_
  filter_upwards [hh.positive, hh.tendsto_log.eventually_ge_atTop 0] with n hp hx
  change 0 ≤ Real.log (1 / h n) at hx
  exact (gain_cost (A := A) hp (Real.rpow_pos_of_pos (by positivity) _) hR C K q he).symm

/-- The tail of the truncated measurement table dominates the fixed
polynomial loss coming from the probe moments. -/
theorem tendsto_tail (hh : ReportScaleBound h a δ) (hA : 1 < A)
    {c : ℝ} (hc : 0 < c) (q : ℝ) :
    Tendsto (fun n => h n ^ (-q) * Real.exp (-(c * depth A (h n)))) atTop (𝓝 0) := by
  have hb := cutoff_decay (A := A) (γ := 1) hh hc (by rw [mul_one]; exact hA) (q+1)
  refine squeeze_zero_norm' ?_ hh.tendsto_zero
  filter_upwards [hh.positive, hb] with n hn he
  rw [Real.rpow_one] at he
  rw [Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left he (Real.rpow_nonneg hn.le _)).trans_eq
    (by rw [← Real.rpow_add hn, neg_add_cancel_left, Real.rpow_one])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Local
end
