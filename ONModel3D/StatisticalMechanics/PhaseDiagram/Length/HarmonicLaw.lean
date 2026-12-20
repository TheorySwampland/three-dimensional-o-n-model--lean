module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.ZonalIdentity
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.HarmonicReading
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.Stabilizer
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.ZeroPlane

/-! The real part of the single-site formula in embedding/charge-axis.md
(1), for arbitrary ergodic Gibbs states. The proof uses the actual
aligned plane comparison and the stabilizer of the one-site law.
At zero mean only the second moment is required for sphere.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Length

variable {N : ℕ+} {i j : Fin N} {β m : ℝ}
    {μ : ProbabilityMeasure (SpinConfiguration N)}

theorem pole_harmonic (hij : i ≠ j) (hN : 3 ≤ N.val) (hβ : 0 < β)
    (he : IsErgodicGibbsState β μ) (hm : 0 < m) (hmag : magnetization μ = m • pole i)
    (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (l : ℕ) :
    (∫ σ, harmonic i j l (U (σ 0).val) ∂μ.toMeasure) =
      (∫ σ, (zonal i j l).eval ((σ 0).val i) ∂μ.toMeasure) * harmonic i j l (U (pole i)) := by
  have hf : Continuous (fun x => harmonic i j l (U x)) :=
    (continuous_harmonic i j l).comp U.continuous
  rw [← Hidden.integral_fixedAverage hij hN hβ he hm hmag hf,← integral_mul_const]
  exact integral_congr_ae (ae_of_all _ fun σ => fixedAverage_harmonic hij hij (by omega) U l (σ 0))

theorem pole_harmonic_lower (hij : i ≠ j) (hN : 3 ≤ N.val) (hβ : 0 < β)
    (he : IsErgodicGibbsState β μ) (hm : 0 < m) (hmag : magnetization μ = m • pole i)
    {l : ℕ} (hl : 0 < l) :
    m^(l^2) ≤ ∫ σ, (zonal i j l).eval ((σ 0).val i) ∂μ.toMeasure := by
  have hi : magnetization μ i = m := by simp [hmag,pole_apply]
  have hj : magnetization μ j = 0 := by simp [hmag,pole_apply,hij.symm]
  have hp := Hidden.harmonic_lower hij hN hβ he (hm.trans_eq hi.symm) hj hl
  have hr := pole_harmonic hij hN hβ he hm hmag (LinearIsometryEquiv.refl ℝ _) l
  have h₁ : harmonic i j l (pole i) = 1 := by simp [harmonic,pole_apply,hij.symm]
  change (∫ σ, harmonic i j l (σ 0).val ∂μ.toMeasure) =
    (∫ σ, (zonal i j l).eval ((σ 0).val i) ∂μ.toMeasure) * harmonic i j l (pole i) at hr
  rw [h₁,mul_one] at hr
  rw [hi,hr] at hp
  exact hp

theorem harmonic_coefficient (hij : i ≠ j) (hN : 3 ≤ N.val) (hβ : 0 < β)
    (he : IsErgodicGibbsState β μ) (hm : 0 < ‖magnetization μ‖) {l : ℕ} (hl : 0 < l) :
    ∃ (v : Spin N) (a : ℝ), magnetization μ = ‖magnetization μ‖ • v.val ∧
      ‖magnetization μ‖^(l^2) ≤ a ∧
      ∀ U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N,
        (∫ σ, harmonic i j l (U (σ 0).val) ∂μ.toMeasure) = a * harmonic i j l (U v.val) := by
  let r := ‖magnetization μ‖
  let w := r • pole i
  let V := (ℝ ∙ (magnetization μ - w))ᗮ.reflection
  have hw : ‖magnetization μ‖ = ‖w‖ := by
    simp only [w,r,norm_smul,norm_pole,mul_one,Real.norm_of_nonneg hm.le]
  have hv : V (magnetization μ) = w := Submodule.reflection_sub hw
  have hmag : magnetization (rotateLaw V μ) = r • pole i := (magnetization_rotate V μ).trans hv
  let v : Spin N := ⟨V.symm (pole i),by
    rw [Metric.mem_sphere,dist_zero_right,LinearIsometryEquiv.norm_map,norm_pole]⟩
  have hv' : magnetization μ = r • v.val := by
    apply V.injective
    rw [hv,map_smul]
    exact congrArg (r • ·) (V.apply_symm_apply (pole i)).symm
  refine ⟨v,_,hv',pole_harmonic_lower hij hN hβ (ergodic_rotate V he) hm hmag hl,?_⟩
  intro U
  let W := V.symm.trans U
  have hp := pole_harmonic hij hN hβ (ergodic_rotate V he) hm hmag W l
  have hc : Continuous (fun σ : SpinConfiguration N => harmonic i j l (W (σ 0).val)) :=
    (continuous_harmonic i j l).comp (W.continuous.comp (continuous_spin N 0))
  refine Eq.trans ?_ hp
  rw [rotateLaw,ProbabilityMeasure.toMeasure_map,
    integral_map (rotateConfig V).measurable.aemeasurable hc.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with σ
  change harmonic i j l (U (σ 0).val) = harmonic i j l (U (V.symm (V (σ 0).val)))
  rw [V.symm_apply_apply]

theorem circleMoments (hij : i ≠ j) (hN : 3 ≤ N.val) (hβ : 0 < β) :
    CircleMoments β i j := by
  intro ν hr l hl
  obtain ⟨v,a,hv,ha,h⟩ := harmonic_coefficient hij hN hβ ν.property hr hl
  exact ⟨v,a,hv,(pow_pos hr _).trans_le ha,h⟩

theorem secondReading (hij : i ≠ j) (hN : 3 ≤ N.val) (hβ : 0 < β) :
    SecondReading β i := by
  refine ⟨zonal i j 2,fun t _ => zonal_two hij (by omega) t,
    (circleMoments hij hN hβ).positive hij (by decide),?_⟩
  intro ν hr
  have hm : magnetization ν.val = 0 := norm_eq_zero.mp hr
  rw [reading_zonal hij]
  simp only [Hidden.harmonic_two_rotate_zero hij hN hβ ν.property hm,integral_zero]

theorem highReadings (hij : i ≠ j) (hN : 3 ≤ N.val) (hβ : 0 < β) :
    HighReadings β i := (circleMoments hij hN hβ).high hij

end Length

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
