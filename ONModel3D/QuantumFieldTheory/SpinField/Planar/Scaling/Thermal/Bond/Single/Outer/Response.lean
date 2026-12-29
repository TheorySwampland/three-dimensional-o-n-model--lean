module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer.Factor
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! One exterior reading determines the response of a fixed pair at all
sufficiently small dyadic radii in the normalized spin law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open NonGaussian (betaChi)
open QFTInfra.CFT QFTInfra.Foundation Stress.Geometry
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ e a : ℝ} {A H : Infrared.Dipole}
    {hg : Dose.Leg.Geometry K Δ}
open Dose.Recovery (candidate)
open Equator.Law (dimension)
open Equator.Rigid (Measured Growth normalizedKernel)
open Bond.Stationary (spinLaw)
open Infrared Infrared.Correlation


open Reheat.Reconstruction hiding value inverted

def exterior (hg : Dose.Leg.Geometry K Δ) (e : ℝ) (A : Infrared.Dipole) :=
  ‖Channel.ground hg e‖ * ∫ u, distancePower e u * weight Δ e A u

theorem value_integral (hg : Dose.Leg.Geometry K Δ) (e : ℝ) (hw : Windows A H) :
    (∫ w, value hg e A H w) = exterior hg e A * strength hg e H / ((2:ℝ)^e)^2 := by
  have he : ∫ w : Layout, distancePower e w.1 * weight Δ e A w.1 * weight Δ e H w.2 =
      (∫ u, distancePower e u * weight Δ e A u) * (∫ v, weight Δ e H v) :=
    integral_prod_mul (fun u => distancePower e u * weight Δ e A u) (weight Δ e H)
  rw [funext (value_eq hg e hw),integral_mul_const,he,exterior,strength]
  ring

theorem scalar_limit (hw : Windows A H) (hl : Level hg e a)
    (hi : ∀ k, Integrable (integrand K Δ A H k)) :
    Tendsto (fun k => (∫ w, integrand K Δ A H k w) / Moment.weight e k) atTop
      (𝓝 (exterior hg e A * strength hg e H / ((2:ℝ)^e)^2)) := by
  have hm : Integrable (fun w => |integrand K Δ A H 0 w| + mass A H w * 144 + mass A H w * 144) :=
    ((hi 0).abs.add (hw.integrable.mul_const 144)).add (hw.integrable.mul_const 144)
  rw [← value_integral hg e hw]
  simp_rw [← integral_div]
  refine tendsto_integral_of_dominated_convergence _
    (fun k => ((hi k).div_const _).aestronglyMeasurable) hm
    (fun k => Eventually.of_forall fun w => ?_) (Eventually.of_forall (value_limit hw hl))
  have h₀ := error_bound hw hl w 0
  simp only [Moment.weight,pow_zero,Real.one_rpow,one_mul] at h₀
  have hk := error_bound hw hl w k
  have hu : Moment.weight a k ≤ Moment.weight e k :=
    Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) (neg_le_neg hl.gap.le)
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (Moment.weight_pos _ _),div_le_iff₀' (Moment.weight_pos _ _)]
  have hc := mul_le_mul_of_nonneg_right hu (mul_nonneg (hw.nonneg w) (by norm_num : (0:ℝ) ≤ 144))
  have hv : |value hg e A H w| ≤ |integrand K Δ A H 0 w| + mass A H w * 144 := by
    rw [abs_of_nonneg (hw.value_nonneg hl _)]
    linarith only [(abs_le.mp h₀).1,le_abs_self (integrand K Δ A H 0 w)]
  have ht := (abs_sub_abs_le_abs_sub (integrand K Δ A H k w)
    (Moment.weight e k * value hg e A H w)).trans hk
  rw [abs_mul,abs_of_pos (Moment.weight_pos _ _)] at ht
  linarith only [ht,hc,mul_le_mul_of_nonneg_left hv (Moment.weight_pos e k).le]

theorem response {ν : Collision.State} {S : LatticeFamily} {f : RealTest} {u : ℕ → ℕ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hw : Measured ν S f) (h : Uniqueness.Realizes ν S f u Q)
    (hg : Dose.Leg.Geometry (normalizedKernel Q) (dimension f Q)) (hw' : Windows A H) :
    Tendsto (fun k => one (spinLaw Q) (dimension f Q) A H k / Moment.weight (candidate f Q) k)
      atTop (𝓝 (exterior hg (candidate f Q) A * strength hg (candidate f Q) H /
        ((2:ℝ)^(candidate f Q))^2)) := by
  obtain ⟨_,hl⟩ := level hν hS hf hw h hg
  obtain ⟨_,ht,hc⟩ := hw.primary hν hS hf h.cluster
  obtain ⟨_,hh⟩ := Growth.of_twist hν Current.bounded_twist
  have hp := hh.unit hν hS hf h.cluster
  have hP : spinLaw Q ∈ Reheat.family S := ⟨_,_,_,Bond.Stationary.row hν hS hf h hp⟩
  have hk := Bond.Stationary.kernel hν hS hf h.cluster hp
  have hc' := Equator.Rigid.normalized_conformal hc
  rw [← hk] at hc'
  have hi (k : ℕ) := smear hS hP (Bond.Stationary.spin_scales hp ht) hc' k
    (hw'.apart (one_le_pow₀ one_le_two)) hw'.shell
  rw [hk] at hi
  exact (scalar_limit hw' hl (fun k => (hi k).1)).congr fun k => congrArg (· / _) (hi k).2.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer
end
