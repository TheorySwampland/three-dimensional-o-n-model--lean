module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope.Interval
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

/-! One-sided integration by parts on a coordinate line, as in heat.md (7).
Subtracting the signed flux from a sufficiently steep linear function gives
a monotone function. Its singular increase has the favorable sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Differential

open MeasureTheory Set

local notation "U" => Icc (0 : ℝ) 1

/-- The increase of a monotone function dominates the integral of its ordinary
derivative, even in the presence of a singular part. -/
theorem monotone_derivative {F : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b) (hm : MonotoneOn F (Icc 0 b)) :
    IntegrableOn (deriv F) (Icc 0 b) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 b), 0 ≤ deriv F t) ∧
      (∫ t in Icc 0 b, deriv F t) ≤ F b - F 0 := by
  have hm' : MonotoneOn F (uIcc 0 b) := by rwa [uIcc_of_le hb]
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hb).mp hm'.intervalIntegrable_deriv,
    ?_, ?_⟩
  · rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
    exact hm.derivWithin_nonneg
  · have h0 : F 0 ≤ F b := hm (left_mem_Icc.mpr hb) (right_mem_Icc.mpr hb) hb
    have h := hm'.intervalIntegral_deriv_mem_uIcc
    rw [uIcc_of_le (sub_nonneg.mpr h0), intervalIntegral.integral_of_le hb,
      ← integral_Icc_eq_integral_Ioc] at h
    exact h.2

/-- A signed flux with an upper increment bound and nonnegative total increase
has an integrable derivative of nonnegative integral. The norm bound is uniform
in the other coordinates. -/
theorem integral_flux {F G : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ a ∈ U, ∀ b ∈ U, a ≤ b → F b - F a ≤ M * (b - a)) (h01 : F 0 ≤ F 1)
    (hd : ∀ᵐ t ∂volume.restrict U, HasDerivAt F (G t) t) :
    IntegrableOn G U ∧ 0 ≤ (∫ t in U, G t) ∧ (∫ t in U, ‖G t‖) ≤ 2 * M := by
  let m := fun t => M * t - F t
  have hm : MonotoneOn m U := by
    intro a ha b hb hab
    dsimp only [m]
    linarith only [h a ha b hb hab]
  obtain ⟨hi, hp, hb⟩ := monotone_derivative zero_le_one hm
  have he : G =ᵐ[volume.restrict U] fun t => M - deriv m t := by
    filter_upwards [hd] with t ht
    have h1 : HasDerivAt m (M - G t) t :=
      (((hasDerivAt_id' t).const_mul M).sub ht).congr_deriv (by ring)
    rw [h1.deriv, sub_sub_cancel]
  have hG : IntegrableOn G U := ((integrable_const M).sub hi).congr he.symm
  have h0 : 0 ≤ ∫ t in U, G t := by
    rw [integral_congr_ae he, integral_sub (integrable_const _) hi, Slope.integral_unit_const]
    dsimp only [m] at hb
    linarith
  refine ⟨hG, h0, ?_⟩
  have h1 : (∫ t in U, ‖G t‖) ≤ ∫ t in U, M + deriv m t := by
    refine integral_mono_ae hG.norm ((integrable_const _).add hi) ?_
    filter_upwards [he, hp] with t ht ht'
    rw [ht, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  rw [integral_add (integrable_const _) hi, Slope.integral_unit_const] at h1
  dsimp only [m] at hb
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Differential
end
