module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.FirstMoment
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.Mean
import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.AngleGap
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Moment

/-! The weighted one-site charge bound in embedding/charge-axis.md, line 22,
and continuity/resample.md, line 138. The projected weight and the radius
are fixed throughout the conditional angle comparison. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.Critical
open Activation (Record pr continuous_pr)
open Charge (coord discRadius discRadius_nonneg)
open Amplitude (alignedExterior circleLaw inside regenerate updateSample integral_circleLaw
  integral_regenerate integral_alignedUpdate continuous_regenerate_pr continuous_aligned_regenerate
  pr_alignedExterior)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
  {D : Finset Site}

private theorem regenerate_power_eq (hij : i ≠ j) (β : ℝ) (hx : (0 : Site) ∈ D)
    (l : ℕ) (H : C(Record i j,ℝ)) (a : Circle) {U : Record i j}
    (τ : SpinConfiguration N) (hp : pr i j τ = U) :
    regenerate hij β D U τ (fun σ => H (pr i j σ) * ((a : ℂ) * (sample i j σ)^l).re) =
      H U * discRadius (U 0)^l * ∫ z, XY.realTest (XY.evaluation (⟨0,hx⟩ : ↥D) ^ l) a z
        ∂(circleLaw hij β τ (inside D U)).toMeasure := by
  rw [regenerate,← integral_circleLaw,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  have hu := pr_updateSample_of_exterior hij τ (Length.exteriorAngle i j τ)
    (fun y _ => join_of_exteriorAngle hij τ hp y) z
  have he : updateSample hij τ (inside D U) z 0 = Charge.joinSpin hij (U 0,z ⟨0,hx⟩) :=
    dite_eq_left hx
  have ht : XY.realTest (XY.evaluation (⟨0,hx⟩ : ↥D) ^ l) a z =
      ((z ⟨0,hx⟩ : ℂ)^l * (a : ℂ)).re := by
    simp only [XY.realTest,ContinuousMap.coe_mk,ContinuousMonoidHom.pow_apply,
      XY.re,Circle.coe_mul,Circle.coe_pow]
    rfl
  rw [hu,sample,he,Charge.coord_joinSpin,mul_pow,← Complex.ofReal_pow,
    mul_comm (a : ℂ),mul_assoc,Complex.re_ofReal_mul,ht,mul_assoc]

variable {hij : i ≠ j}

theorem Aligned.power_le (h : Aligned hij β μ ν) (hβ : 0 ≤ β)
    (l : ℕ) (H : C(Record i j,ℝ)) (hH : ∀ U, 0 ≤ H U) (a : Circle) :
    (∫ σ, H (pr i j σ) * ((a : ℂ) * (sample i j σ)^l).re ∂μ.toMeasure) ≤
      ∫ σ, H (pr i j σ) * ((sample i j σ)^l).re ∂ν.toMeasure := by
  let F (b : Circle) (σ : SpinConfiguration N) := H (pr i j σ) * ((b : ℂ) * (sample i j σ)^l).re
  have hc (b : Circle) : Continuous (F b) :=
    (H.continuous.comp (continuous_pr i j)).mul
      (Complex.continuous_re.comp (((continuous_sample i j).pow l).const_mul (b : ℂ)))
  suffices (∫ σ, F a σ ∂μ.toMeasure) ≤ ∫ σ, F 1 σ ∂ν.toMeasure by
    simpa only [F,Circle.coe_one,one_mul] using this
  refine h.retains.lower (F 1) (hc 1) _ ?_
  filter_upwards [eventually_ge_atTop ({0} : Finset Site)] with D hD
  have hx := Finset.singleton_subset_iff.mp hD
  rw [integral_alignedUpdate hij β D μ (hc 1),← integral_regenerate hij h.source D (hc a)]
  refine integral_mono
    ((continuous_regenerate_pr hij β D (hc a)).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((continuous_aligned_regenerate hij β D (hc 1)).integrable_of_hasCompactSupport
      (.of_compactSpace _)) ?_
  intro τ
  dsimp only [F]
  rw [regenerate_power_eq hij β hx l H a τ rfl,
    regenerate_power_eq hij β hx l H 1 _ (pr_alignedExterior hij (pr i j τ))]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hH _) (pow_nonneg (discRadius_nonneg _) _))
  have he : Amplitude.extend τ (inside D (pr i j τ)) = pr i j τ := by
    funext y
    by_cases hy : y ∈ D <;> simp [Amplitude.extend,inside,hy]
  simpa only [he] using Length.circleLaw_le_aligned hij hβ τ (inside D (pr i j τ))
    (XY.evaluation ⟨0,hx⟩ ^ l) a

theorem Aligned.power_im_zero (h : Aligned hij β μ ν) (hβ : 0 ≤ β)
    (l : ℕ) (H : C(Record i j,ℝ)) (hH : ∀ U, 0 ≤ H U)
    (he : (∫ σ, H (pr i j σ) * ((sample i j σ)^l).re ∂μ.toMeasure) =
      ∫ σ, H (pr i j σ) * ((sample i j σ)^l).re ∂ν.toMeasure) :
    (∫ σ, H (pr i j σ) * ((sample i j σ)^l).im ∂μ.toMeasure) = 0 := by
  let F (σ : SpinConfiguration N) := (H (pr i j σ) : ℂ) * (sample i j σ)^l
  have hc : Continuous F :=
    (Complex.continuous_ofReal.comp (H.continuous.comp (continuous_pr i j))).mul
      ((continuous_sample i j).pow l)
  have hi := hc.integrable_of_hasCompactSupport (μ := μ.toMeasure) (.of_compactSpace _)
  let w := ∫ σ, F σ ∂μ.toMeasure
  obtain ⟨a,ha⟩ := XY.exists_align w
  have hr : w.re = ∫ σ, H (pr i j σ) * ((sample i j σ)^l).re ∂μ.toMeasure := by
    refine (integral_re hi).symm.trans ?_
    exact integral_congr_ae (ae_of_all _ fun σ => Complex.re_ofReal_mul _ _)
  have ht : (w * (a : ℂ)).re =
      ∫ σ, H (pr i j σ) * ((a : ℂ) * (sample i j σ)^l).re ∂μ.toMeasure := by
    unfold w
    rw [← integral_mul_const]
    refine (integral_re (hi.mul_const _)).symm.trans ?_
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    change (F σ * (a : ℂ)).re = _
    unfold F
    rw [mul_assoc,mul_comm _ (a : ℂ),Complex.re_ofReal_mul]
  rw [ha,Complex.ofReal_re] at ht
  have hz := XY.im_eq_zero_of_norm_le ((ht.trans_le (h.power_le hβ l H hH a)).trans_eq
    (he.symm.trans hr.symm))
  refine Eq.trans ?_ ((integral_im hi).trans hz)
  exact integral_congr_ae (ae_of_all _ fun σ => (Complex.im_ofReal_mul _ _).symm)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden
end
