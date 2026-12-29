module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ.Positive
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-! Finite positive smearings in the original Gibbs state. The cost from
the outside window is its actual mass to the discarded exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Infrared (Observable)
open scoped Topology InnerProductSpace

variable {ν : Bond.State} {S : LatticeFamily} {I : Finset Site} {δ : ℝ}


variable {ι κ : Type*} {t : Finset ι} {s : Finset κ}

theorem mixedCov_symm (ν : Bond.State) (X Y : Observable) :
    mixedCov ν X Y = mixedCov ν Y X := by
  rw [mixedCov_eq,mixedCov_eq,ProbabilityTheory.covariance_comm]

theorem mixedCov_sum_right (ν : Bond.State) (X : Observable) (t : Finset ι)
    (c : ι → ℝ) (Y : ι → Observable) :
    mixedCov ν X (∑ i ∈ t, c i • Y i) = ∑ i ∈ t, c i * mixedCov ν X (Y i) := by
  simp only [mixedCov,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  have hh (i : ι) :
      Integrable (fun σ => Infrared.center ν X σ * (c i * Y i σ)) ν.toMeasure := by
    apply Continuous.integrable_of_hasCompactSupport _ (.of_compactSpace _)
    exact (Infrared.center ν X).continuous.mul ((Y i).continuous.const_mul _)
  rw [integral_finsetSum _ (fun i _ => hh i)]
  exact Finset.sum_congr rfl fun i _ => by simp only [mul_left_comm _ (c i),integral_const_mul]

theorem mixedCov_sum_left (ν : Bond.State) (X : ι → Observable) (t : Finset ι)
    (c : ι → ℝ) (Y : Observable) :
    mixedCov ν (∑ i ∈ t, c i • X i) Y = ∑ i ∈ t, c i * mixedCov ν (X i) Y := by
  rw [mixedCov_symm,mixedCov_sum_right]
  exact Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (mixedCov_symm ν _ _)

theorem weighted_power (t : Finset ι) (c F : ι → ℝ)
    (hc : ∀ i ∈ t, 0 ≤ c i) (hF : ∀ i ∈ t, 0 ≤ F i)
    (hd : 0 < δ) (hu : δ < 1) :
    (∑ i ∈ t, c i * (F i)^(1-δ)) ≤
      (∑ i ∈ t, c i)^δ * (∑ i ∈ t, c i * F i)^(1-δ) := by
  let M := ∑ i ∈ t, c i
  have hm : 0 ≤ M := Finset.sum_nonneg hc
  rcases hm.eq_or_lt with he | he
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg hc).mp he.symm
    have hv : ∑ i ∈ t, c i * (F i)^(1-δ) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hz i hi,zero_mul]
    rw [hv]
    exact mul_nonneg (Real.rpow_nonneg hm _)
      (Real.rpow_nonneg (Finset.sum_nonneg fun i hi => mul_nonneg (hc i hi) (hF i hi)) _)
  have hw (i) (hi : i ∈ t) : 0 ≤ M⁻¹ * c i := mul_nonneg (inv_pos.mpr he).le (hc i hi)
  have ht : ∑ i ∈ t, M⁻¹ * c i = 1 := by
    rw [← Finset.mul_sum,inv_mul_cancel₀ he.ne']
  have hp := (Real.concaveOn_rpow (sub_nonneg.mpr hu.le) (sub_le_self (1:ℝ) hd.le)).le_map_sum
    (p := F) hw ht hF
  simp only [smul_eq_mul,mul_assoc,← Finset.mul_sum] at hp
  rw [inv_mul_le_iff₀ he,Real.mul_rpow (inv_pos.mpr he).le
      (Finset.sum_nonneg fun i hi => mul_nonneg (hc i hi) (hF i hi)),
    Real.inv_rpow he.le,← mul_assoc,← div_eq_mul_inv,show M / M^(1-δ) = M^δ by rw [Real.rpow_sub he,Real.rpow_one]; have hp' := Real.rpow_pos_of_pos he δ; field_simp] at hp
  exact hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ
end
