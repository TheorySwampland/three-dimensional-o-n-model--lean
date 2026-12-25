module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row.Noise
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Tree.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! From the probabilities at two levels to the moments, slow/far.md, the section on the return
from the thresholds to the moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row

open Finset MeasureTheory

variable {Ω : Type} [Fintype Ω]

/-- The weights of a tree as a measure. -/
def law [MeasurableSpace Ω] (T : Schatten.Tree Ω) : Measure Ω :=
  ∑ ω, ENNReal.ofReal (T.weight ω) • Measure.dirac ω

theorem lintegral_law [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] (T : Schatten.Tree Ω) {f : Ω → ℝ}
    (hf : ∀ ω, 0 ≤ f ω) : ∫⁻ ω, ENNReal.ofReal (f ω) ∂law T = ENNReal.ofReal (T.mean f) := by
  rw [law,lintegral_finsetSum_measure,Schatten.Tree.mean,
    ENNReal.ofReal_sum_of_nonneg fun ω _ => mul_nonneg (T.pos ω).le (hf ω)]
  refine sum_congr rfl fun ω _ => ?_
  rw [lintegral_smul_measure,lintegral_dirac,smul_eq_mul,ENNReal.ofReal_mul (T.pos ω).le]

theorem law_apply [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] (T : Schatten.Tree Ω) (P : Ω → Prop) :
    law T {ω | P ω} = ENNReal.ofReal (prob T P) := by
  classical
  have h₁ := lintegral_law T (f := fun ω => if P ω then 1 else 0) fun ω => by split_ifs <;> norm_num
  have h₂ : T.mean (fun ω => if P ω then 1 else 0) = prob T P := by
    rw [prob_eq,Schatten.Tree.mean,sum_filter]
    exact sum_congr rfl fun ω _ => by split_ifs <;> simp
  rw [h₂] at h₁
  rw [← h₁,← lintegral_indicator_one (MeasurableSet.of_discrete)]
  refine lintegral_congr fun ω => ?_
  by_cases h : P ω <;> simp [h]

/-- A bound of the moments from the probabilities at two levels. -/
theorem mean_of_level {p : ℝ} (hp : 0 < p) (T : Schatten.Tree Ω) {Z B : Ω → ℝ} (hZ : ∀ ω, 0 ≤ Z ω)
    (hB : ∀ ω, 0 ≤ B ω) (h : ∀ t > 0, prob T (fun ω => 2*t < Z ω) ≤
      prob T (fun ω => t < B ω) + (2^p)⁻¹/2 * prob T (fun ω => t ≤ Z ω)) :
    T.mean (fun ω => Z ω ^ p) ≤ 2 * 2^p * T.mean fun ω => B ω ^ p := by
  let _ : MeasurableSpace Ω := ⊤
  have _ : DiscreteMeasurableSpace Ω := ⟨fun _ => trivial⟩
  let δ : ℝ := (2^p)⁻¹/2
  have hδ : 0 ≤ δ := by positivity
  have hZ' (ω : Ω) : 0 ≤ Z ω / 2 := div_nonneg (hZ ω) (by norm_num)
  have m (f : Ω → ℝ) : AEMeasurable f (law T) := (Measurable.of_discrete).aemeasurable
  have k₁ := lintegral_rpow_eq_lintegral_meas_lt_mul (law T) (Filter.Eventually.of_forall hZ') (m _) hp
  have k₂ := lintegral_rpow_eq_lintegral_meas_lt_mul (law T) (Filter.Eventually.of_forall hB) (m _) hp
  have k₃ := lintegral_rpow_eq_lintegral_meas_le_mul (law T) (Filter.Eventually.of_forall hZ) (m _) hp
  have k₄ : ∫⁻ t in Set.Ioi (0:ℝ), law T {ω | t < Z ω / 2} * ENNReal.ofReal (t ^ (p-1)) ≤
      (∫⁻ t in Set.Ioi (0:ℝ), law T {ω | t < B ω} * ENNReal.ofReal (t ^ (p-1))) +
        ENNReal.ofReal δ * ∫⁻ t in Set.Ioi (0:ℝ), law T {ω | t ≤ Z ω} * ENNReal.ofReal (t ^ (p-1)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_add_left]
    · refine setLIntegral_mono_ae' measurableSet_Ioi (Filter.Eventually.of_forall fun t ht => ?_)
      rw [← mul_assoc,← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ zero_le
      rw [law_apply,law_apply,law_apply,← ENNReal.ofReal_mul hδ,
        ← ENNReal.ofReal_add (prob_nonneg T _) (mul_nonneg hδ (prob_nonneg T _))]
      refine ENNReal.ofReal_le_ofReal (le_trans (prob_mono T fun ω hω => ?_) (h t ht))
      linarith
    · refine Measurable.mul (Antitone.measurable fun s t hst => measure_mono fun ω hω => ?_)
        (measurable_id.pow_const _).ennreal_ofReal
      exact hst.trans_lt hω
  have k₅ : ∫⁻ ω, ENNReal.ofReal ((Z ω / 2) ^ p) ∂law T ≤ (∫⁻ ω, ENNReal.ofReal (B ω ^ p) ∂law T) +
      ENNReal.ofReal δ * ∫⁻ ω, ENNReal.ofReal (Z ω ^ p) ∂law T := by
    rw [k₁,k₂,k₃]
    refine (mul_le_mul_of_nonneg_left k₄ zero_le).trans_eq ?_
    rw [mul_add,mul_left_comm]
  rw [lintegral_law T fun ω => Real.rpow_nonneg (hZ' ω) p,lintegral_law T fun ω => Real.rpow_nonneg (hB ω) p,
    lintegral_law T fun ω => Real.rpow_nonneg (hZ ω) p,← ENNReal.ofReal_mul hδ] at k₅
  have n₁ : 0 ≤ T.mean fun ω => B ω ^ p := Schatten.Tree.mean_nonneg fun ω => Real.rpow_nonneg (hB ω) p
  have n₂ : 0 ≤ T.mean fun ω => Z ω ^ p := Schatten.Tree.mean_nonneg fun ω => Real.rpow_nonneg (hZ ω) p
  rw [← ENNReal.ofReal_add n₁ (mul_nonneg hδ n₂),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg n₁ (mul_nonneg hδ n₂))] at k₅
  have k₆ : T.mean (fun ω => (Z ω / 2) ^ p) = (2^p)⁻¹ * T.mean fun ω => Z ω ^ p := by
    rw [← T.mean_mul]
    congr 1
    funext ω
    rw [Real.div_rpow (hZ ω) (by norm_num),div_eq_inv_mul]
  rw [k₆] at k₅
  have h2 : (0:ℝ) < 2^p := by positivity
  have k₇ : (2^p)⁻¹/2 * T.mean (fun ω => Z ω ^ p) ≤ T.mean fun ω => B ω ^ p := by
    simp only [δ] at k₅
    linarith
  have k₈ := mul_le_mul_of_nonneg_left k₇ (by positivity : (0:ℝ) ≤ 2 * 2^p)
  refine le_trans (le_of_eq ?_) k₈
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row
end
