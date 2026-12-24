module

public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Bump
import Mathlib.Analysis.SpecificLimits.Normed

/-! Tangential bumps times Poisson kernels of the normal character. The unit
mass concentrates on the common period of the three characters, uniformly
small on every compact set that avoids it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity

open Filter MeasureTheory
open scoped Topology

/-- The integral of a Poisson kernel through the resolvent. -/
theorem integral_disk {H : Torus → ℝ} (hH : Integrable H haar) {v : Site} {w : ℂ} (hw : ‖w‖ < 1) :
    Integrable (fun t => disk (w * wave v t) * H t) haar ∧
    ∫ t, disk (w * wave v t) * H t ∂haar =
      (2 * (∫ t, (1 - w * wave v t)⁻¹ * (H t : ℂ) ∂haar)).re - ∫ t, H t ∂haar := by
  have hR : Integrable (fun t => 2 * ((1 - w * wave v t)⁻¹ * (H t : ℂ))) haar := by
    obtain ⟨M,hM⟩ := (isCompact_range (continuous_resolvent hw v)).isBounded.exists_norm_le
    exact (hH.ofReal.bdd_mul (continuous_resolvent hw v).aestronglyMeasurable
      (.of_forall fun t => hM _ (Set.mem_range_self t))).const_mul 2
  have he (t : Torus) : disk (w * wave v t) * H t =
      (2 * ((1 - w * wave v t)⁻¹ * (H t : ℂ))).re - H t := by
    rw [← mul_assoc,Complex.re_mul_ofReal,disk,Complex.sub_re,Complex.one_re]
    ring
  simp only [he]
  refine ⟨hR.re.sub hH,?_⟩
  refine (integral_sub hR.re hH).trans ?_
  congr 1
  rw [← integral_const_mul]
  exact integral_re hR

theorem continuous_disk {w : ℂ} (hw : ‖w‖ < 1) (v : Site) :
    Continuous fun t => disk (w * wave v t) :=
  Complex.continuous_re.comp
    ((continuous_const.mul (continuous_resolvent hw v)).sub continuous_const)

def radius (N : ℕ) : ℝ := 1 - 1 / ((N : ℝ) + 1) ^ 3

theorem radius_nonneg (N : ℕ) : 0 ≤ radius N := by
  unfold radius
  rw [sub_nonneg,div_le_one (by positivity)]
  exact one_le_pow₀ (by linarith [N.cast_nonneg (α := ℝ)])

theorem radius_lt_one (N : ℕ) : radius N < 1 := by
  unfold radius
  linarith [show 0 < 1 / ((N:ℝ) + 1) ^ 3 by positivity]

theorem norm_radius (N : ℕ) : ‖(radius N : ℂ)‖ < 1 := by
  rw [Complex.norm_real,Real.norm_of_nonneg (radius_nonneg N)]
  exact radius_lt_one N

namespace Frame

variable (F : Frame) (N : ℕ)

def peak (t : Torus) : ℝ := disk (radius N * wave F.normal.v t) * F.bump N t

theorem peak_nonneg (t : Torus) : 0 ≤ F.peak N t :=
  mul_nonneg (disk_nonneg (norm_resolvent_lt (norm_radius N) t)) (F.bump_nonneg N t)

theorem continuous_peak : Continuous (F.peak N) :=
  (continuous_disk (norm_radius N) _).mul (F.continuous_bump N)

theorem integral_peak : ∫ t, F.peak N t ∂haar = 1 := by
  have hb : Integrable (F.bump N) haar := by
    simpa only [mul_one] using density_one.integrable_mul (F.continuous_bump N)
  have hs := hasSum_resolvent (v := F.normal.v) hb.ofReal (norm_radius N)
  have h0 (j : ℕ) (hj : j ≠ 0) :
      (radius N : ℂ) ^ j * ∫ t, wave F.normal.v t ^ j * ((F.bump N t : ℝ) : ℂ) ∂haar = 0 := by
    simp only [← wave_nsmul]
    refine mul_eq_zero_of_right _ (F.wave_bump_eq_zero N ?_)
    rw [F.normal.ht_nsmul_v]
    exact mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hj)
  have h1 := hs.unique (hasSum_single 0 h0)
  unfold peak
  rw [(integral_disk hb (norm_radius N)).2]
  refine (congrArg (fun z : ℂ => (2 * z).re - ∫ t, F.bump N t ∂haar) h1).trans ?_
  simp only [pow_zero,one_mul]
  rw [integral_complex_ofReal,F.integral_bump]
  norm_num

end Frame
end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity
end
