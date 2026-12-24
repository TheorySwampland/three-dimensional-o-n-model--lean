module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence.Phase

/-! The conditional second-moment test with a finite remote endpoint.
The two orientations contribute equally after summing over the window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence

open MeasureTheory StatisticalMechanics.PhaseDiagram Bridge
open Charge (realHarmonic continuous_realHarmonic)

variable {β : ℝ} [IsBoundaryPhase β]

local notation "μ" => XY.freeState β
local notation "G" => spinTwoPoint μ

def reading (S : Finset Site) (σ : SpinConfiguration 2) : ℝ :=
  ∑ x ∈ S, realHarmonic x σ

theorem continuous_reading (S : Finset Site) : Continuous (reading S) :=
  continuous_finsetSum _ fun x _ => continuous_realHarmonic x

theorem source_square_nonneg (b : Site) (S : Finset Site) (s t : ℝ) :
    0 ≤ ∫ σ, source 0 b σ * (s * reading S σ - t)^2 ∂(μ).toMeasure := by
  let F := fun u : Site → ℝ => (s * (∑ x ∈ S, (2 * u x - 1)) - t)^2
  have hc : Continuous F := by unfold F; fun_prop
  simpa only [reading,realHarmonic_square,F] using
    source_nonneg Threshold.beta_pos 0 b hc (fun _ => sq_nonneg _)

theorem source_first (b : Site) (S : Finset Site) :
    (∫ σ, source 0 b σ * reading S σ ∂(μ).toMeasure) =
      (∑ x ∈ S, Arm.visitMoment μ x b) / 4 := by
  simp only [reading,Finset.mul_sum]
  have hi (x : Site) : Integrable (fun σ => source 0 b σ * realHarmonic x σ) (μ).toMeasure :=
    ((continuous_source 0 b).mul (continuous_realHarmonic x)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [integral_finsetSum _ (fun x _ => hi x), Finset.sum_div]
  simp only [integral_source_first]

theorem source_second (b : Site) (S : Finset Site) :
    (∫ σ, source 0 b σ * (reading S σ)^2 ∂(μ).toMeasure) =
      (∑ x ∈ S, ∑ y ∈ S, six β b x y) / 4 := by
  have hi (x y : Site) : Integrable (fun σ => source 0 b σ *
      (realHarmonic x σ * realHarmonic y σ)) (μ).toMeasure :=
    ((continuous_source 0 b).mul ((continuous_realHarmonic x).mul
      (continuous_realHarmonic y))).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [reading,sq,Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun y _ => hi x y)]
  simp only [integral_finsetSum _ (fun y _ => hi _ y),integral_source_second,
    ← Finset.sum_div,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun x y => six β b y x)]
  ring

theorem source_moment_bound (b : Site) (S : Finset Site) :
    (∑ x ∈ S, Arm.visitMoment μ x b)^2 ≤ 2 * G b * (∑ x ∈ S, ∑ y ∈ S, six β b x y) := by
  let A := ∑ x ∈ S, Arm.visitMoment μ x b
  have hc := continuous_source 0 b
  have h := source_square_nonneg (β := β) b S (2 * G b) A
  have hi : Integrable (fun σ => source 0 b σ * (reading S σ)^2) (μ).toMeasure :=
    (hc.mul ((continuous_reading S).pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (fun σ => source 0 b σ * reading S σ) (μ).toMeasure :=
    (hc.mul (continuous_reading S)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hk : Integrable (source 0 b) (μ).toMeasure :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (σ) : source 0 b σ * (2 * G b * reading S σ - A)^2 =
      4 * (G b)^2 * (source 0 b σ * (reading S σ)^2) -
      4 * G b * A * (source 0 b σ * reading S σ) + A^2 * source 0 b σ := by ring
  simp_rw [he] at h
  have hsub : Integrable (fun σ => 4 * (G b)^2 * (source 0 b σ * (reading S σ)^2) -
      4 * G b * A * (source 0 b σ * reading S σ)) (μ).toMeasure :=
    (hi.const_mul _).sub (hj.const_mul _)
  rw [integral_add hsub (hk.const_mul _),
    integral_sub (hi.const_mul _) (hj.const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul,source_first,source_second,integral_source] at h
  apply le_of_mul_le_mul_left _ (Arm.spinTwoPoint_pos (Threshold.beta_pos (β := β)) b)
  unfold A at h
  linarith only [h]

theorem source_ratio_bound (b : Site) (S : Finset Site) :
    (∑ x ∈ S, Arm.visitMoment μ x b / G b)^2 ≤
      2 * (∑ x ∈ S, ∑ y ∈ S, six β b x y / G b) := by
  have hp := Arm.spinTwoPoint_pos (Threshold.beta_pos (β := β)) b
  simp only [← Finset.sum_div,div_pow,← mul_div_assoc]
  rw [div_le_div_iff₀ (sq_pos_of_pos hp) hp]
  refine (mul_le_mul_of_nonneg_right (source_moment_bound b S) hp.le).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence
end
