module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Average.Walk

/-! Averaged spin moments and the projection identity of the conditional mean under the free density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction

open MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Capacity
open scoped Topology ComplexConjugate InnerProductSpace ENNReal
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
variable (g : Bridge.Graph I E) (S : Finset I)
  {F G : (I → Spin 2) → ℝ}

omit [Fintype I] [DecidableEq I] in
theorem coord_cont (i : Fin 2) (a : I) : Continuous (coord i a) := by
  have hc : Continuous (fun σ : I → Spin 2 => (σ a).val) :=
    (continuous_apply a).subtypeVal
  exact (EuclideanSpace.proj i).continuous.comp hc

omit [Fintype I] [DecidableEq I] in
theorem density_one : Continuous (density g 1) :=
  (density_cont g).comp (continuous_const.prodMk continuous_id)

theorem moment_cont (hf : Continuous F) :
    Continuous fun ξ => fixedMoment g S ξ F := by
  refine continuousOn_univ.mp (continuousOn_integral_of_compact_support
    (f := fun ξ η => F (splice S η ξ) * density g 1 (splice S η ξ))
    isCompact_univ ?_ (fun _ z _ hz => (hz (Set.mem_univ z)).elim))
  exact ((hf.mul (density_one g)).comp ((continuous_splice S).comp continuous_swap)).continuousOn

def mean (F : (I → Spin 2) → ℝ) (ξ : I → Spin 2) := fixedMean g S ξ F

theorem mean_cont (hf : Continuous F) : Continuous (mean g S F) :=
  (moment_cont g S hf).div ((fixed_cont g S).comp (continuous_id.prodMk continuous_const))
    fun ξ => (fixed_pos g S ξ 1).ne'

theorem mean_congr {ξ ξ' : I → Spin 2} (h : ∀ x ∈ S, ξ x = ξ' x) :
    mean g S F ξ = mean g S F ξ' := by
  have he (η : I → Spin 2) : splice S η ξ = splice S η ξ' := by
    funext i
    by_cases hi : i ∈ S
    · simp [splice,hi,h i hi]
    simp [splice,hi]
  simp only [mean,fixedMean,fixedVacuum,fixedMoment,he]

theorem mean_splice (η ξ : I → Spin 2) :
    mean g S F (splice S η ξ) = mean g S F ξ :=
  mean_congr g S fun i hi => by simp [splice,hi]

theorem integral_moment (hf : Continuous F) :
    (∫ ξ, fixedMoment g S ξ F ∂LeeYang.prior I 2) =
      ∫ ξ, F ξ * density g 1 ξ ∂LeeYang.prior I 2 :=
  average_splice S (hf.fun_mul (density_one g))

theorem integral_mean_mul (hf : Continuous F) (hg : Continuous G) :
    (∫ ξ, mean g S F ξ * fixedMoment g S ξ G ∂LeeYang.prior I 2) =
      ∫ ξ, mean g S F ξ * G ξ * density g 1 ξ ∂LeeYang.prior I 2 := by
  rw [← integral_moment g S ((mean_cont g S hf).fun_mul hg)]
  simp only [fixedMoment,mean_splice,mul_assoc,integral_const_mul]

theorem mean_projection (hf : Continuous F) (hg : Continuous G)
    (hd : ∀ η ξ, G (splice S η ξ) = G ξ) :
    (∫ ξ, F ξ * G ξ * density g 1 ξ ∂LeeYang.prior I 2) =
      ∫ ξ, mean g S F ξ * G ξ * density g 1 ξ ∂LeeYang.prior I 2 := by
  rw [← integral_moment g S (hf.fun_mul hg),
    ← integral_moment g S ((mean_cont g S hf).fun_mul hg)]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [fixedMoment,mean_splice,hd,mul_right_comm _ (G ξ),integral_mul_const,
    integral_const_mul]
  exact congrArg (· * G ξ) (div_mul_cancel₀ _ (fixed_pos g S ξ 1).ne').symm

theorem covariance_cont (i : Fin 2) (a b : I) :
    Continuous (fun ξ => 2 * covarianceMass g S ξ i a b) :=
  continuous_const.mul ((moment_cont g S ((coord_cont i a).fun_mul (coord_cont i b))).sub
    ((mean_cont g S (coord_cont i a)).mul (moment_cont g S (coord_cont i b))))

theorem covariance_integral (i : Fin 2) (a b : I) :
    (∫ ξ, 2 * covarianceMass g S ξ i a b ∂LeeYang.prior I 2) =
      2 * ((∫ ξ, coord i a ξ * coord i b ξ * density g 1 ξ ∂LeeYang.prior I 2) -
        ∫ ξ, mean g S (coord i a) ξ * coord i b ξ * density g 1 ξ ∂LeeYang.prior I 2) := by
  have hf := coord_cont i a
  have hg := coord_cont i b
  rw [integral_const_mul,← integral_moment g S (hf.fun_mul hg),← integral_mean_mul g S hf hg]
  exact congrArg (2 * ·) (integral_sub ((moment_cont g S (hf.fun_mul hg)).integrable_of_hasCompactSupport
    (.of_compactSpace _)) (((mean_cont g S hf).mul (moment_cont g S hg)).integrable_of_hasCompactSupport
      (.of_compactSpace _)))

theorem covariance_le (i : Fin 2) {a b : I} (ha : a ∉ S) (hb : b ∉ S) :
    ENNReal.ofReal (∫ ξ, 2 * covarianceMass g S ξ i a b ∂LeeYang.prior I 2) ≤
      restrictedMass g S (vacuum g) a b := by
  have hc := covariance_cont g S i a b
  have hmax : Continuous (fun ξ => max (2 * covarianceMass g S ξ i a b) 0) :=
    hc.max continuous_const
  have hm := hmax.integrable_of_hasCompactSupport (μ := LeeYang.prior I 2) (.of_compactSpace _)
  refine (ENNReal.ofReal_le_ofReal (integral_mono
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _)) hm (fun _ => le_max_left _ _))).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hm (Eventually.of_forall fun _ => le_max_right _ _),
    ← average_walk g S a b]
  refine lintegral_mono fun ξ => ?_
  rw [ENNReal.ofReal_max,ENNReal.ofReal_zero,max_eq_left zero_le]
  exact plane_bound g S ξ i a b ha hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction
end
