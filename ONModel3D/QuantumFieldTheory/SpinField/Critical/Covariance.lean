module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Cutoff
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Euclidean

/-! The box variance unit suffices for weak extraction without high
moments or infrared information. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter StatisticalMechanics.PhaseDiagram
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {F : Spacing → SpinConfiguration N → Field N} {hg : ∀ x, 0 ≤ spinTwoPoint ν x}

/-- The total cost of summing the tile envelope, including the constant
in the pointwise seminorm estimate. -/
def envelopeConstant : ℝ := (∑' k, blockWeight k) * 2^4

theorem envelopeConstant_pos : 0 < envelopeConstant :=
  mul_pos (summable_blockWeight.tsum_pos (fun k => (blockWeight_pos k).le) 0
    (blockWeight_pos 0)) (by positivity)

theorem spinForm_le_abs (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (S : Finset Site) (c : Site → ℝ) :
    spinForm ν S c ≤ spinForm ν S (fun x => |c x|) := by
  apply Finset.sum_le_sum
  intro x _
  apply Finset.sum_le_sum
  intro y _
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans_eq (abs_mul _ _)) (hg _)

theorem spinForm_sampleCoeff_le (ht : IsTranslationInvariant ν)
    (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (a : Spacing) (S : Finset Site) (f : RealTest) :
    spinForm ν S (sampleCoeff ν a f) ≤ (envelopeConstant * testSize f)^2 := by
  refine (spinForm_le_abs hg S _).trans ?_
  simpa only [abs_one, one_mul, sampleCoeff, envelopeConstant, mul_assoc] using
    spinForm_sample_le ht hg a S f 1

/-- Each scalar coordinate is dominated by the norm of the vector. -/
theorem integral_cutoff_sq_le (ht : IsTranslationInvariant ν)
    (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (a : Spacing) (i : Fin N) (f : RealTest) (S : Finset Site) :
    (∫ σ, (cutoff ν a i f S σ)^2 ∂ν.toMeasure) ≤ (envelopeConstant * testSize f)^2 := by
  have h := continuous_weightedSpin (N := N) S (sampleCoeff ν a f)
  have hu := (continuous_cutoff ν a i f S).pow 2
  refine le_trans (integral_mono (hu.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((h.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)) ?_) ?_
  · intro σ
    change (cutoff ν a i f S σ)^2 ≤ ‖weightedSpin S (sampleCoeff ν a f) σ‖^2
    rw [← sq_abs (cutoff ν a i f S σ), ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le _ i) 2
  · exact (integral_norm_sq_spin_sum ht S (sampleCoeff ν a f)).trans_le
      (spinForm_sampleCoeff_le ht hg a S f)

theorem integral_component_sq_le (ht : IsTranslationInvariant ν)
    (hF : IsLatticeField (varianceUnit ν hg) F) (a : Spacing) (i : Fin N) (f : RealTest) :
    (∫ σ, (F a σ (componentTest i f))^2 ∂ν.toMeasure) ≤
      (envelopeConstant * testSize f)^2 :=
  le_of_tendsto' (tendsto_integral_cutoff hF a i f (continuous_id.pow 2))
    (integral_cutoff_sq_le ht hg a i f)

/-- At the susceptibility unit every mesh sequence admits a weakly
convergent subsequence, even without requiring that it vanish. -/
theorem exists_weak_subseq_of_nonneg (ht : IsTranslationInvariant ν)
    (hF : IsLatticeField (varianceUnit ν hg) F) (a : ℕ → Spacing) :
    ∃ (k : ℕ → ℕ) (μ : FieldLaw N), StrictMono k ∧
      Tendsto (fun j => ν.map (F (a (k j)))) atTop (𝓝 μ) := by
  apply exists_weak_subseq (fun j => ν.map (F (a j)))
  intro i
  refine ⟨testSize, envelopeConstant^2, continuous_testSize, sq_nonneg _, fun j f => ⟨?_,?_⟩⟩
  · exact hF.integrable ν _ ((continuous_eval_const (componentTest i f)).pow 2)
  · rw [hF.power_integral, ← mul_pow]
    exact integral_component_sq_le ht hF (a j) i f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
