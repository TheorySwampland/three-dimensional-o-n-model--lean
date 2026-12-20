module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Mixing
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Opposite bounded changes of density average back to the original spin
law. A change supported away from a region preserves that DLR equation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {S T Λ : Finset Site} {t : ℝ}

/-- Centered linear change of density. -/
def tiltWeight (ν : ProbabilityMeasure (SpinConfiguration N)) (G : C(SpinConfiguration N,ℝ))
    (t : ℝ) : C(SpinConfiguration N,ℝ) :=
  ⟨fun σ => 1 + t * (G σ - readings ν G),by fun_prop⟩

theorem tiltWeight_nonneg (ν : ProbabilityMeasure (SpinConfiguration N))
    (G : C(SpinConfiguration N,ℝ)) (ht : |t| * (2 * ‖G‖) ≤ 1) (σ : SpinConfiguration N) :
    0 ≤ tiltWeight ν G t σ := by
  have hb : |G σ - readings ν G| ≤ 2 * ‖G‖ := by
    rw [two_mul,← Real.norm_eq_abs]
    exact (norm_sub_le _ _).trans (add_le_add (G.norm_coe_le_norm σ) (integral_bound ν G))
  have ha : |t * (G σ - readings ν G)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hb (abs_nonneg t)).trans ht
  change 0 ≤ 1 + t * (G σ - readings ν G)
  linarith only [(abs_le.mp ha).1]

theorem integral_tiltWeight (ν : ProbabilityMeasure (SpinConfiguration N))
    (G : C(SpinConfiguration N,ℝ)) (t : ℝ) :
    (∫ σ, tiltWeight ν G t σ ∂ν.toMeasure) = 1 := by
  have hi : Integrable G ν.toMeasure :=
    G.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  change (∫ σ, 1 + t * (G σ - readings ν G) ∂ν.toMeasure) = 1
  have hj : Integrable (fun σ => G σ - readings ν G) ν.toMeasure :=
    hi.sub (integrable_const _)
  rw [integral_add (integrable_const _) (hj.const_mul t),
    integral_const_mul,integral_sub hi (integrable_const _)]
  simp [readings]

def tiltLaw (ν : ProbabilityMeasure (SpinConfiguration N)) (G : C(SpinConfiguration N,ℝ))
    (t : ℝ) (ht : |t| * (2 * ‖G‖) ≤ 1) : ProbabilityMeasure (SpinConfiguration N) :=
  ⟨ν.toMeasure.withDensity (fun σ => ENNReal.ofReal (tiltWeight ν G t σ)),by
    constructor
    have hi : Integrable (tiltWeight ν G t) ν.toMeasure :=
      (tiltWeight ν G t).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (tiltWeight_nonneg ν G ht)),
      integral_tiltWeight, ENNReal.ofReal_one]⟩

theorem integral_tiltLaw (ν : ProbabilityMeasure (SpinConfiguration N))
    (G : C(SpinConfiguration N,ℝ)) (ht : |t| * (2 * ‖G‖) ≤ 1) (F : SpinConfiguration N → ℝ) :
    (∫ σ, F σ ∂(tiltLaw ν G t ht).toMeasure) =
      ∫ σ, F σ * tiltWeight ν G t σ ∂ν.toMeasure := by
  change (∫ σ, F σ ∂ν.toMeasure.withDensity (fun σ => ENNReal.ofReal (tiltWeight ν G t σ))) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (tiltWeight ν G t).continuous.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with σ
  rw [ENNReal.toReal_ofReal (tiltWeight_nonneg ν G ht σ),smul_eq_mul,mul_comm]

theorem readings_tiltLaw (ν : ProbabilityMeasure (SpinConfiguration N))
    (G : C(SpinConfiguration N,ℝ)) (ht : |t| * (2 * ‖G‖) ≤ 1) (F : C(SpinConfiguration N,ℝ)) :
    readings (tiltLaw ν G t ht) F = readings ν F +
      t * (readings ν (F * G) - readings ν F * readings ν G) := by
  have hi : Integrable F ν.toMeasure :=
    F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (fun σ => F σ * G σ) ν.toMeasure :=
    (F.continuous.mul G.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (σ : SpinConfiguration N) :
      F σ * tiltWeight ν G t σ = F σ + t * (F σ * G σ - F σ * readings ν G) := by
    change F σ * (1 + t * (G σ - readings ν G)) = _
    ring
  rw [readings,integral_tiltLaw]
  simp only [he]
  have hk : Integrable (fun σ => F σ * G σ - F σ * readings ν G) ν.toMeasure :=
    hj.sub (hi.mul_const _)
  rw [integral_add hi (hk.const_mul t),integral_const_mul,
    integral_sub hj (hi.mul_const _),integral_mul_const]
  rfl

theorem opposite_tilts (ν : ProbabilityMeasure (SpinConfiguration N))
    (G : C(SpinConfiguration N,ℝ)) (ht : |t| * (2 * ‖G‖) ≤ 1)
    (ht' : |-t| * (2 * ‖G‖) ≤ 1) :
    pairLaw (tiltLaw ν G t ht) (tiltLaw ν G (-t) ht')
      (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num) = ν := by
  apply readings_injective N
  funext F
  rw [readings, integral_pairLaw _ _ _ _ _ F.continuous]
  change 1/2 * readings (tiltLaw ν G t ht) F + 1/2 * readings (tiltLaw ν G (-t) ht') F = _
  rw [readings_tiltLaw,readings_tiltLaw]
  ring

theorem resampling_tilt_exterior (hg : IsGibbsState β ν)
    (G : C(Pattern N T,ℝ)) (ht : |t| * (2 * ‖observe G‖) ≤ 1)
    (hd : Disjoint T Λ) (F : C(Pattern N S,ℝ)) :
    (∫ σ, observe F σ ∂(tiltLaw ν (observe G) t ht).toMeasure) =
      ∫ σ, resample β Λ (observe F) σ ∂(tiltLaw ν (observe G) t ht).toMeasure := by
  let H : C(SpinConfiguration N,ℝ) := ⟨_,continuous_resample β Λ (observe F)⟩
  have he : readings ν (observe F) = readings ν H := hg Λ S F
  have hmul : readings ν (observe F * observe G) = readings ν (H * observe G) := by
    obtain ⟨K,hK⟩ := exists_product_observe F G
    have hid := (isGibbsState_iff β ν).mp hg Λ _ K
    rw [hK] at hid
    simp only [resample_mul_exterior _ _ G hd] at hid
    exact hid
  change readings (tiltLaw ν (observe G) t ht) (observe F) =
    readings (tiltLaw ν (observe G) t ht) H
  rw [readings_tiltLaw,readings_tiltLaw,he,hmul]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
