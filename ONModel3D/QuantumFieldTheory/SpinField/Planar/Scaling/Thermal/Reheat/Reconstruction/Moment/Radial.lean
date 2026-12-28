module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Moment.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Moment.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Radial
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Ring

/-! The signed remainder condition is equivalent to two tests of
ordinary dyadic dipole covariances. The variation bound is uniform
over the finite difference tables. The endpoint limit only concerns
the differences starting at the first scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Moment

open Critical Filter MeasureTheory
open Infrared (Dipole Radial covariance)
open scoped Topology

def residual (Q : FieldLaw 2) (H A : Dipole) (Δ e α x y : ℝ) (k : ℕ) :=
  (covariance Q (fun t => t^(-2*Δ)) H A 1 (2^k) - weight e k * (x*y)) /
    weight (e + 4*α) k

private theorem ratio (a E : ℝ) (k : ℕ) :
    ((2:ℝ)^(a-E))^k = weight E k / weight a k := by
  rw [weight_pow,weight_pow,← div_pow,← Real.rpow_sub zero_lt_two,
    show -E - -a = a-E by ring]

variable {Q : FieldLaw 2} {H A : Dipole} {Δ e α x y D : ℝ}

theorem radial_iff : Regular (residual Q H A Δ e α x y) D ↔ Radial Q H A Δ e α x y D := by
  let a := e + 4*α
  constructor
  · intro h
    obtain ⟨μ,f,hf,hd,hs,he⟩ := h.measure a
    refine ⟨μ,f,hf,hd,hs,?_⟩
    intro k
    have hk := he k
    unfold residual at hk
    rw [mul_div_cancel₀ _ (weight_pos a k).ne'] at hk
    exact (sub_eq_iff_eq_add'.mp hk)
  · rintro ⟨μ,f,hf,hd,hs,he⟩
    let r (E : ℝ) := (2:ℝ)^(a-E)
    have hr : Measurable r :=
      (show Continuous r from
        (Real.continuous_const_rpow (show (2:ℝ) ≠ 0 from two_ne_zero)).comp
          (show Continuous (fun E : ℝ => a-E) from continuous_const.sub continuous_id)).measurable
    have hm : ∀ᵐ E ∂μ, r E ∈ Set.Ioc 0 1 :=
      hs.mono fun E hE => ⟨Real.rpow_pos_of_pos zero_lt_two _,
        Real.rpow_le_one_of_one_le_of_nonpos one_le_two (sub_nonpos.mpr hE)⟩
    refine regular_of_integral hf hr hm hd fun k => ?_
    rw [residual,he,weight,add_sub_cancel_left,← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun E => ?_)
    change weight E k * f E / weight a k = r E ^ k * f E
    rw [show r E ^ k = _ from ratio a E k,div_mul_eq_mul_div]

def leading (Q : FieldLaw 2) (H A : Dipole) (Δ e : ℝ) :=
  limUnder atTop fun k : ℕ =>
    ((2:ℝ)^k)^e * covariance Q (fun t => t^(-2*Δ)) H A 1 (2^k)

def Test (Q : FieldLaw 2) (H A : Dipole) (Δ e α D : ℝ) : Prop :=
  0 < leading Q H A Δ e ∧ Regular (residual Q H A Δ e α (leading Q H A Δ e) 1) D

theorem leading_limit (h : Radial Q H A Δ e α x 1 D) (hα : 0 < α) :
    Tendsto (fun k : ℕ => ((2:ℝ)^k)^e * covariance Q (fun t => t^(-2*Δ)) H A 1 (2^k))
      atTop (𝓝 x) := by
  have hr := ((tendsto_rpow_neg_atTop (show 0 < 4*α by positivity)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1:ℝ) < 2))).mul_const D
  rw [zero_mul] at hr
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) ?_ hr)
  intro k
  rw [Real.dist_eq]
  simpa only [mul_one] using! h.error k

theorem leading_eq (h : Radial Q H A Δ e α x 1 D) (hα : 0 < α) :
    leading Q H A Δ e = x :=
  (leading_limit h hα).limUnder_eq

theorem test_iff (hα : 0 < α) :
    Test Q H A Δ e α D ↔ ∃ p > (0:ℝ), Radial Q H A Δ e α p 1 D := by
  refine ⟨fun h => ⟨_,h.1,radial_iff.mp h.2⟩,?_⟩
  rintro ⟨p,hp,h⟩
  rw [Test,leading_eq h hα]
  exact ⟨hp,radial_iff.mpr h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Moment
end
