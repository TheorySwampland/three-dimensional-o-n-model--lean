module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Temperature

/-! Ergodicity follows if each pair of continuous cylinder observations has
arbitrarily small covariance at some displacement. This formulation allows
a uniform bound to pass through weak limits before taking large distances. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {S T : Finset Site}

def lagCovariance (ν : ProbabilityMeasure (SpinConfiguration N)) (F G : C(SpinConfiguration N,ℝ))
    (a : Site) : ℝ :=
  (∫ σ, F σ * G (shift a σ) ∂ν.toMeasure) -
    readings ν F * ∫ σ, G (shift a σ) ∂ν.toMeasure

theorem continuous_lagCovariance (F G : C(SpinConfiguration N,ℝ)) (a : Site) :
    Continuous fun ν => lagCovariance ν F G a := by
  let H : C(SpinConfiguration N,ℝ) := G.comp ⟨_,continuous_shift a⟩
  exact (ProbabilityMeasure.continuous_integral_continuousMap (F * H)).sub
    ((ProbabilityMeasure.continuous_integral_continuousMap F).mul
      (ProbabilityMeasure.continuous_integral_continuousMap H))

theorem lagCovariance_centered (ν : ProbabilityMeasure (SpinConfiguration N))
    (F G : C(SpinConfiguration N,ℝ)) (a : Site) :
    lagCovariance ν F G a =
      ∫ σ, (F σ - readings ν F) * G (shift a σ) ∂ν.toMeasure := by
  have hc : Continuous fun σ => G (shift a σ) := G.continuous.comp (continuous_shift a)
  simp only [lagCovariance,sub_mul]
  rw [integral_sub,integral_const_mul]
  · exact (F.continuous.mul hc).integrable_of_hasCompactSupport (.of_compactSpace _)
  · exact (continuous_const.mul hc).integrable_of_hasCompactSupport (.of_compactSpace _)

/-- A single displacement may be chosen separately for each tolerance and test pair. -/
def HasSmallCovariance (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ (S T : Finset Site) (F : C(Pattern N S,ℝ)) (G : C(Pattern N T,ℝ))
    (ε : ℝ), 0 < ε → ∃ a, |lagCovariance ν (observe F) (observe G) a| ≤ ε

private theorem shifted_error (ht : IsTranslationInvariant ν) {g : SpinConfiguration N → ℝ}
    (hg : Integrable g ν.toMeasure) (hinv : ∀ a, ∀ᵐ σ ∂ν.toMeasure, g (shift a σ) = g σ)
    (H : C(SpinConfiguration N,ℝ)) (a : Site) :
    (∫ σ, ‖g σ - H (shift a σ)‖ ∂ν.toMeasure) =
      ∫ σ, ‖g σ - H σ‖ ∂ν.toMeasure := by
  let D := fun σ => ‖g σ - H σ‖
  have hd : AEStronglyMeasurable D (ν.toMeasure.map (shift a)) := by
    rw [show ν.toMeasure.map (shift a) = ν.toMeasure from (ht a).map_eq]
    exact (hg.aestronglyMeasurable.sub H.continuous.aestronglyMeasurable).norm
  have he := integral_map (φ := shift a) (ht a).aemeasurable hd
  rw [show ν.toMeasure.map (shift a) = ν.toMeasure from (ht a).map_eq] at he
  refine (integral_congr_ae ?_).trans he.symm
  filter_upwards [hinv a] with σ hσ
  simp only [D,hσ]

theorem centered_mul_invariant_zero (ht : IsTranslationInvariant ν) (hc : HasSmallCovariance ν)
    {g : SpinConfiguration N → ℝ} (hg : Integrable g ν.toMeasure)
    (hinv : ∀ a, ∀ᵐ σ ∂ν.toMeasure, g (shift a σ) = g σ) (F : C(Pattern N S,ℝ)) :
    (∫ σ, (observe F σ - readings ν (observe F)) * g σ ∂ν.toMeasure) = 0 := by
  let D : C(SpinConfiguration N,ℝ) := ⟨_,(observe F).continuous.sub
    (continuous_const (y := readings ν (observe F)))⟩
  change (∫ σ, D σ * g σ ∂ν.toMeasure) = 0
  apply norm_le_zero_iff.mp
  apply le_of_forall_pos_le_add
  intro ε hε
  have hd : 0 < ‖D‖ + 1 := by positivity
  obtain ⟨T,G,hG⟩ := exists_cylinder_approximation hg (div_pos (half_pos hε) hd)
  obtain ⟨a,ha⟩ := hc S T F G _ (half_pos hε)
  let H : C(SpinConfiguration N,ℝ) := (observe G).comp ⟨_,continuous_shift a⟩
  have hz : ‖∫ σ, D σ * H σ ∂ν.toMeasure‖ ≤ ε/2 := by
    rw [lagCovariance_centered,← Real.norm_eq_abs] at ha
    exact ha
  have hi := hg.bdd_mul D.continuous.aestronglyMeasurable
    (Eventually.of_forall D.norm_coe_le_norm)
  have hj : Integrable (fun σ => D σ * H σ) ν.toMeasure :=
    (D.continuous.mul H.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hk : Integrable (fun σ => ‖g σ - H σ‖) ν.toMeasure :=
    (hg.sub (H.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))).norm
  have hclose : (∫ σ, ‖g σ - H σ‖ ∂ν.toMeasure) < ε/2 / (‖D‖ + 1) :=
    (shifted_error ht hg hinv (observe G) a).trans_lt hG
  have hdiff : ‖(∫ σ, D σ * g σ ∂ν.toMeasure) - ∫ σ, D σ * H σ ∂ν.toMeasure‖ ≤ ε/2 := by
    rw [← integral_sub hi hj]
    calc
      _ ≤ ∫ σ, (‖D‖ + 1) * ‖g σ - H σ‖ ∂ν.toMeasure := by
        apply norm_integral_le_of_norm_le (hk.const_mul _)
        filter_upwards with σ
        rw [← mul_sub,norm_mul]
        exact mul_le_mul_of_nonneg_right ((D.norm_coe_le_norm σ).trans
          (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _)
      _ ≤ ε/2 := by
        rw [integral_const_mul,mul_comm]
        exact ((lt_div_iff₀ hd).mp hclose).le
  rw [zero_add]
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add hdiff hz).trans_eq (add_halves _))

theorem ergodic_of_smallCovariance (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν)
    (hc : HasSmallCovariance ν) : IsErgodicGibbsState β ν := by
  refine ⟨hg,ht,?_⟩
  intro E hE hinv
  by_cases hp : ν.toMeasure E = 0
  · exact Or.inl hp
  right
  let g := E.indicator fun _ => (1 : ℝ)
  have hi : Integrable g ν.toMeasure := (integrable_const _).indicator hE
  have he (a) : ∀ᵐ σ ∂ν.toMeasure, g (shift a σ) = g σ := by
    filter_upwards [hinv a] with σ hσ
    have h : shift a σ ∈ E ↔ σ ∈ E := hσ
    by_cases hs : σ ∈ E
    · simp [g,hs,h.mpr hs]
    · simp [g,hs,mt h.mp hs]
  have heq : condition ν E hp = ν := by
    apply ext_of_observe
    intro S F
    let H := observe F
    have hz := centered_mul_invariant_zero ht hc hi he F
    have hid (σ : SpinConfiguration N) :
        (observe F σ - readings ν (observe F)) * g σ =
          E.indicator (fun τ => H τ - readings ν H) σ := by
      by_cases h : σ ∈ E <;> simp [g,h,H]
    simp only [hid] at hz
    rw [integral_indicator hE, integral_sub
      (H.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) (integrable_const _),
      setIntegral_const,smul_eq_mul] at hz
    change (∫ σ, H σ ∂((ν.toMeasure E)⁻¹ • ν.toMeasure.restrict E)) = readings ν H
    rw [integral_smul_measure, sub_eq_zero.mp hz, smul_eq_mul, measureReal_def,
      ENNReal.toReal_inv, inv_mul_cancel_left₀
        (ENNReal.toReal_ne_zero.mpr ⟨hp,measure_ne_top _ _⟩)]
  have hs := condition_self hE hp
  rwa [heq] at hs

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
