module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Block
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.ChargeCovariance
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WallRotation

/-! In a planar ergodic state with nonzero magnetization the orbit
isometry takes the plus axis to the magnetization direction. Reading
along these axes therefore gives identical covariances. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open MeasureTheory ProbabilityTheory
open StatisticalMechanics
open StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (covariance_comp)
open scoped InnerProductSpace

variable {β m : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {e : Spin 2}

private theorem covariance_profile_eq_plus (hβ : 0 < β) (he : IsErgodicGibbsState β ν)
    (hm : 0 < m) (hmag : magnetization ν = m • e.val)
    {F G : (Site → ℝ) → ℝ} (hF : Continuous F) (hG : Continuous G) :
    covariance (fun σ : SpinConfiguration 2 => F (fun x => ⟪e.val,(σ x).val⟫_ℝ))
      (fun σ => G (fun y => ⟪e.val,(σ y).val⟫_ℝ)) ν.toMeasure =
    covariance (fun σ : SpinConfiguration 2 => F (fun x => ⟪XY.axis.val,(σ x).val⟫_ℝ))
      (fun σ => G (fun y => ⟪XY.axis.val,(σ y).val⟫_ℝ)) (XY.plusState β).toMeasure := by
  have hlen := (uniqueIsotropic_two hβ).length he
  rw [hmag,norm_smul,Real.norm_of_nonneg hm.le,norm_eq_of_mem_sphere,mul_one] at hlen
  obtain ⟨U,rfl⟩ := (uniqueIsotropic_two hβ).orbit he (XY.plus_ergodic hβ.le)
  rw [magnetization_rotate,XY.plus_mean hβ.le,← hlen,U.map_smul] at hmag
  have hu : U XY.axis.val = e.val := smul_right_injective _ hm.ne' hmag
  let p (σ : SpinConfiguration 2) (x : Site) := ⟪e.val,(σ x).val⟫_ℝ
  have hp : Continuous p := continuous_pi fun x =>
    continuous_const.inner (𝕜 := ℝ) (continuous_spin 2 x)
  have hrot (σ : SpinConfiguration 2) (x : Site) :
      p (rotateConfig U σ) x = ⟪XY.axis.val,(σ x).val⟫_ℝ := by
    change ⟪e.val,U (σ x).val⟫_ℝ = _
    rw [← hu,U.inner_map_map]
  refine (covariance_comp (rotateConfig_measurePreserving U (XY.plusState β))
    ((hF.comp hp).memLp_of_hasCompactSupport (.of_compactSpace _))
    ((hG.comp hp).memLp_of_hasCompactSupport (.of_compactSpace _))).symm.trans ?_
  simp only [Function.comp_def,funext (hrot _)]

theorem covariance_two_eq_plus (hβ : 0 < β) (he : IsErgodicGibbsState β ν)
    (hm : 0 < m) (hmag : magnetization ν = m • e.val) (x y : Site) :
    covariance (fun σ : SpinConfiguration 2 => ⟪e.val,(σ x).val⟫_ℝ)
      (fun σ => ⟪e.val,(σ y).val⟫_ℝ) ν.toMeasure =
    covariance (fun σ : SpinConfiguration 2 => ⟪XY.axis.val,(σ x).val⟫_ℝ)
      (fun σ => ⟪XY.axis.val,(σ y).val⟫_ℝ) (XY.plusState β).toMeasure :=
  covariance_profile_eq_plus hβ he hm hmag (continuous_apply x) (continuous_apply y)

theorem covariance_two_nonneg (hβ : 0 < β) (he : IsErgodicGibbsState β ν)
    (hm : 0 < m) (hmag : magnetization ν = m • e.val) (x y : Site) :
    0 ≤ covariance (fun σ : SpinConfiguration 2 => ⟪e.val,(σ x).val⟫_ℝ)
      (fun σ => ⟪e.val,(σ y).val⟫_ℝ) ν.toMeasure := by
  rw [covariance_two_eq_plus hβ he hm hmag]
  exact XY.plusState_axis_covariance_nonneg hβ.le x y

theorem windowCov_two_eq_plus (hβ : 0 < β) (he : IsErgodicGibbsState β ν)
    (hm : 0 < m) (hmag : magnetization ν = m • e.val) (R : ℕ) :
    windowCov ν.toMeasure R (fun σ => ⟪e.val,(σ 0).val⟫_ℝ) (fun σ => ⟪e.val,(σ 0).val⟫_ℝ) =
    windowCov (XY.plusState β).toMeasure R (fun σ => ⟪XY.axis.val,(σ 0).val⟫_ℝ)
      (fun σ => ⟪XY.axis.val,(σ 0).val⟫_ℝ) := by
  have hc : Continuous (fun v : Site → ℝ => ∑ x ∈ box R, v x) :=
    continuous_finsetSum _ fun x _ => continuous_apply x
  have hw (a : Spin 2) : windowSum R (fun σ => ⟪a.val,(σ 0).val⟫_ℝ) =
      fun σ => ∑ x ∈ box R, ⟪a.val,(σ x).val⟫_ℝ := by
    funext σ
    simp only [windowSum_apply,shift,add_zero]
  rw [windowCov,windowCov,hw,hw,covariance_profile_eq_plus hβ he hm hmag hc hc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
