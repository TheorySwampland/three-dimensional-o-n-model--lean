module

public import ONModel3D.StatisticalMechanics.ExternalField.Statement
public import ONModel3D.StatisticalMechanics.ExternalField.Kernel.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Resampling

/-! An averaged upper bound for every exterior configuration bounds the mean
of each stationary field state. When the mean attains the bound, the
conditional errors vanish in mean, which fixes the value in every Gibbs
law that has bounded density with respect to the stationary state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.Critical.Activation (shifted translate_le)
open scoped InnerProductSpace NNReal Topology

variable {N : ℕ+} {β h α : ℝ} {e : Spin N} {F : C(SpinConfiguration N, ℝ)}
  {μ ν : ProbabilityMeasure (SpinConfiguration N)}

private theorem integrable (μ : ProbabilityMeasure (SpinConfiguration N))
    {G : SpinConfiguration N → ℝ} (hG : Continuous G) : Integrable G μ.toMeasure :=
  hG.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- The conditional expectation of the translated test. -/
def reading (β : ℝ) (e : Spin N) (h : ℝ) (Λ : Finset Site) (F : C(SpinConfiguration N, ℝ))
    (x : Site) (σ : SpinConfiguration N) : ℝ :=
  fieldResample β e h Λ (F.comp ⟨_, continuous_shift x⟩) σ

theorem continuous_reading (Λ : Finset Site) (x : Site) : Continuous (reading β e h Λ F x) :=
  continuous_fieldResample β e h Λ _

theorem integral_reading (ht : IsTranslationInvariant μ) (hμ : IsFieldGibbs β e h μ)
    (Λ : Finset Site) (x : Site) :
    (∫ σ, reading β e h Λ F x σ ∂μ.toMeasure) = ∫ σ, F σ ∂μ.toMeasure := by
  have he := isFieldGibbs_iff.mp hμ Λ (F.comp ⟨_, continuous_shift x⟩)
  refine he.symm.trans ?_
  change (∫ σ, F (shift x σ) ∂μ.toMeasure) = _
  rw [← integral_translate x μ F.continuous, (translationInvariant_iff μ).mp ht]

theorem integral_upper (hF : IsUpper β e h F α) {ε : ℝ} (hε : 0 < ε) :
    ∃ Λ A : Finset Site, A.Nonempty ∧ ∀ μ : ProbabilityMeasure (SpinConfiguration N),
      (∫ σ, ∑ x ∈ A, max 0 (reading β e h Λ F x σ - α) ∂μ.toMeasure) ≤ ε * A.card := by
  obtain ⟨Λ, A, hA, hb⟩ := hF ε hε
  refine ⟨Λ, A, hA, fun μ => ?_⟩
  have hc : Continuous fun σ => ∑ x ∈ A, max 0 (reading β e h Λ F x σ - α) :=
    continuous_finsetSum _ fun x _ =>
      continuous_const.max ((continuous_reading Λ x).sub continuous_const)
  exact (integral_mono (integrable μ hc) (integrable_const _) hb).trans_eq (by simp)

theorem IsUpper.integral_le (hF : IsUpper β e h F α) (ht : IsTranslationInvariant μ)
    (hμ : IsFieldGibbs β e h μ) : (∫ σ, F σ ∂μ.toMeasure) ≤ α := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨Λ, A, hA, hb⟩ := integral_upper hF hε
  have hn : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
  have hi (x : Site) : Integrable (fun σ => reading β e h Λ F x σ - α) μ.toMeasure :=
    integrable μ ((continuous_reading Λ x).sub continuous_const)
  have hs : (∑ x ∈ A, ∫ σ, (reading β e h Λ F x σ - α) ∂μ.toMeasure) ≤ ε * A.card := by
    rw [← integral_finsetSum _ fun x _ => hi x]
    refine (integral_mono (integrable_finsetSum _ fun x _ => hi x) (integrable μ ?_)
      fun σ => Finset.sum_le_sum fun x _ => le_max_right 0 _).trans (hb μ)
    exact continuous_finsetSum _ fun x _ =>
      continuous_const.max ((continuous_reading Λ x).sub continuous_const)
  have he (x : Site) : (∫ σ, (reading β e h Λ F x σ - α) ∂μ.toMeasure) =
      (∫ σ, F σ ∂μ.toMeasure) - α := by
    rw [integral_sub (integrable μ (continuous_reading Λ x)) (integrable_const _),
      integral_reading ht hμ]
    simp
  simp only [he, Finset.sum_const, nsmul_eq_mul] at hs
  nlinarith only [hs, hn]

/-- The common error of the conditional expectations in a state attaining the bound. -/
theorem IsUpper.integral_abs_le (hF : IsUpper β e h F α) (ht : IsTranslationInvariant μ)
    (hμ : IsFieldGibbs β e h μ) (hα : (∫ σ, F σ ∂μ.toMeasure) = α) {ε : ℝ} (hε : 0 < ε) :
    ∃ Λ A : Finset Site, A.Nonempty ∧
      ∑ x ∈ A, (∫ σ, |reading β e h Λ F x σ - α| ∂μ.toMeasure) ≤ 2 * ε * A.card := by
  obtain ⟨Λ, A, hA, hb⟩ := integral_upper hF hε
  refine ⟨Λ, A, hA, ?_⟩
  have hc (x : Site) : Continuous fun σ => reading β e h Λ F x σ - α :=
    (continuous_reading Λ x).sub continuous_const
  have hm (x : Site) : Continuous fun σ => max 0 (reading β e h Λ F x σ - α) :=
    continuous_const.max (hc x)
  have he (x : Site) : (∫ σ, |reading β e h Λ F x σ - α| ∂μ.toMeasure) =
      2 * ∫ σ, max 0 (reading β e h Λ F x σ - α) ∂μ.toMeasure := by
    have hz : (∫ σ, (reading β e h Λ F x σ - α) ∂μ.toMeasure) = 0 := by
      rw [integral_sub (integrable μ (continuous_reading Λ x)) (integrable_const _),
        integral_reading ht hμ, hα]
      simp
    have hp (σ : SpinConfiguration N) : |reading β e h Λ F x σ - α| =
        2 * max 0 (reading β e h Λ F x σ - α) - (reading β e h Λ F x σ - α) := by
      rcases le_total 0 (reading β e h Λ F x σ - α) with hs | hs
      · rw [abs_of_nonneg hs, max_eq_right hs]
        ring
      · rw [abs_of_nonpos hs, max_eq_left hs]
        ring
    simp only [hp]
    rw [integral_sub ((integrable μ (hm x)).const_mul 2) (integrable μ (hc x)), hz, sub_zero,
      integral_const_mul]
  simp only [he]
  rw [← Finset.mul_sum, ← integral_finsetSum _ fun x _ => integrable μ (hm x), mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb μ) zero_le_two

theorem IsUpper.integral_eq (hF : IsUpper β e h F α) (ht : IsTranslationInvariant μ)
    (hμ : IsFieldGibbs β e h μ) (hα : (∫ σ, F σ ∂μ.toMeasure) = α)
    (hν : IsFieldGibbs β e h ν) {C : ℝ≥0} (hc : ν.toMeasure ≤ C • μ.toMeasure) :
    (∫ σ, F σ ∂ν.toMeasure) = α := by
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ => ?_) (abs_nonneg _)
  rw [zero_add]
  have hw : (0 : ℝ) < 2 * (C + 1) := by positivity
  obtain ⟨Λ, A, hA, hb⟩ := hF.integral_abs_le ht hμ hα (div_pos hδ hw)
  have hn : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
  have hx (x : Site) : |(∫ σ, F σ ∂ν.toMeasure) - α| ≤
      C * ∫ σ, |reading β e h Λ F x σ - α| ∂μ.toMeasure := by
    let ρ := translate (-x) ν
    have hr : (∫ σ, (reading β e h Λ F x σ - α) ∂ρ.toMeasure) =
        (∫ σ, F σ ∂ν.toMeasure) - α := by
      rw [integral_sub (integrable ρ (continuous_reading Λ x)) (integrable_const _)]
      have hg := isFieldGibbs_iff.mp (hν.translate (-x)) Λ (F.comp ⟨_, continuous_shift x⟩)
      change _ = ∫ σ, reading β e h Λ F x σ ∂ρ.toMeasure at hg
      rw [← hg, integral_translate (-x) ν (F.comp ⟨_, continuous_shift x⟩).continuous]
      have hs (σ : SpinConfiguration N) : shift x (shift (-x) σ) = σ := by
        funext y
        simp [shift]
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, hs, integral_const,
        probReal_univ, one_smul]
    rw [← hr]
    refine abs_integral_le_integral_abs.trans ?_
    have hi : Integrable (fun σ => |reading β e h Λ F x σ - α|) (C • μ.toMeasure) :=
      ((continuous_reading Λ x).sub continuous_const).abs.integrable_of_hasCompactSupport
        (.of_compactSpace _)
    refine (integral_mono_measure (translate_le ht hc (-x))
      (.of_forall fun _ => abs_nonneg _) hi).trans ?_
    rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  have hs := Finset.sum_le_sum fun x (_ : x ∈ A) => hx x
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hs
  have hu := hs.trans (mul_le_mul_of_nonneg_left hb C.coe_nonneg)
  have hd : (C : ℝ) * (2 * (δ / (2 * (C + 1)))) ≤ δ := by
    rw [show (C : ℝ) * (2 * (δ / (2 * (C + 1)))) = δ * (C / (C + 1)) by field_simp]
    exact mul_le_of_le_one_right hδ.le
      ((div_le_one (by positivity)).mpr (le_add_of_nonneg_right zero_le_one))
  refine le_of_mul_le_mul_left (hu.trans ?_) hn
  calc _ = A.card * ((C : ℝ) * (2 * (δ / (2 * (C + 1))))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hd hn.le

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField
end
