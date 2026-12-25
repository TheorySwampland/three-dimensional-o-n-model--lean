module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Tree
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.FieldSimp

/-! The drift of the reports caused by conditioning on an event of the whole record.
The binary Pinsker inequality and its sum along the tree.
The entropy part of non-gaussianity/positive/change.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report

open Finset

/-- Hoeffding's lemma for one binary report with the mean `m`. -/
theorem hoeffding_binary {m : ℝ} (hm : |m| ≤ 1) (θ : ℝ) :
    (1 + m) / 2 * Real.exp (θ * (1 - m)) + (1 - m) / 2 * Real.exp (θ * (-1 - m)) ≤
      Real.exp (θ ^ 2 / 2) := by
  open MeasureTheory ProbabilityTheory in
  obtain ⟨h1, h2⟩ := abs_le.mp hm
  have hp : 0 ≤ (1 + m) / 2 := by linarith
  have hq : 0 ≤ (1 - m) / 2 := by linarith
  let μ : Measure ℝ := ENNReal.ofReal ((1 + m) / 2) • Measure.dirac 1 +
    ENNReal.ofReal ((1 - m) / 2) • Measure.dirac (-1)
  have hμ : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hp hq, ← ENNReal.ofReal_one]
    congr 1
    ring⟩
  have h3 (g : ℝ → ℝ) : ∫ x, g x ∂μ = (1 + m) / 2 * g 1 + (1 - m) / 2 * g (-1) := by
    rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hq, smul_eq_mul, smul_eq_mul]
  have h4 : ∀ᵐ x ∂μ, x ∈ Set.Icc (-1 : ℝ) 1 := by
    simp only [μ, ae_add_measure_iff]
    constructor <;> refine Measure.ae_smul_measure ?_ _ <;>
      simp [ae_dirac_eq]
  have h5 := (hasSubgaussianMGF_of_mem_Icc (X := id) aemeasurable_id h4).mgf_le θ
  have h6 : ∫ x, id x ∂μ = m := by
    rw [h3]
    simp only [id]
    ring
  rw [mgf, h6, h3] at h5
  refine h5.trans_eq ?_
  congr 1
  norm_num

/-- Gibbs' variational inequality at one point. -/
theorem gibbs_point {D : ℝ} (hD : 0 ≤ D) (y : ℝ) : D * y + D - Real.exp y ≤ D * Real.log D := by
  rcases hD.eq_or_lt with rfl | hD
  · simp [Real.exp_nonneg]
  have h1 := Real.add_one_le_exp (y - Real.log D)
  rw [Real.exp_sub, Real.exp_log hD, le_div_iff₀ hD] at h1
  linarith

/-- The binary Pinsker inequality for a change of the density. -/
theorem pinsker_binary {m m' D D' : ℝ} (hm : |m| ≤ 1) (hD : 0 ≤ D) (hD' : 0 ≤ D')
    (h1 : (1 + m) / 2 * D + (1 - m) / 2 * D' = 1)
    (h2 : m' = (1 + m) / 2 * D - (1 - m) / 2 * D') :
    (m' - m) ^ 2 / 2 ≤
      (1 + m) / 2 * D * Real.log D + (1 - m) / 2 * D' * Real.log D' := by
  obtain ⟨h3, h4⟩ := abs_le.mp hm
  set θ := m' - m with hθ
  have h5 := mul_le_mul_of_nonneg_left (gibbs_point hD (θ * (1 - m) + -(θ ^ 2 / 2)))
    (by linarith : 0 ≤ (1 + m) / 2)
  have h6 := mul_le_mul_of_nonneg_left (gibbs_point hD' (θ * (-1 - m) + -(θ ^ 2 / 2)))
    (by linarith : 0 ≤ (1 - m) / 2)
  have h7 := mul_le_mul_of_nonneg_right (hoeffding_binary hm θ) (Real.exp_nonneg (-(θ ^ 2 / 2)))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, add_mul, mul_assoc, mul_assoc,
    ← Real.exp_add, ← Real.exp_add] at h7
  have h8 : θ * ((1 + m) / 2 * D - (1 - m) / 2 * D') -
      (θ * m + θ ^ 2 / 2) * ((1 + m) / 2 * D + (1 - m) / 2 * D') = θ ^ 2 / 2 := by
    rw [h1, ← h2, hθ]
    ring
  linarith

/-- One report: the squared change of the mean is bounded by the increase of the entropy. -/
theorem pinsker_split {a a' c c' : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') (hc : 0 < c) (hc' : 0 < c') :
    (a + a') * ((a - a') / (a + a') - (c - c') / (c + c')) ^ 2 ≤
      2 * (a * Real.log (a / c) + a' * Real.log (a' / c') -
        (a + a') * Real.log ((a + a') / (c + c'))) := by
  rcases (add_nonneg ha ha').eq_or_lt with h | h
  · obtain ⟨rfl, rfl⟩ := (add_eq_zero_iff_of_nonneg ha ha').mp h.symm
    simp
  have hcc : 0 < c + c' := by positivity
  have hm : |(c - c') / (c + c')| ≤ 1 := by
    rw [abs_div, abs_of_pos hcc, div_le_one hcc, abs_le]
    constructor <;> linarith
  have h1 : (1 + (c - c') / (c + c')) / 2 * (a / c / ((a + a') / (c + c'))) = a / (a + a') := by
    field_simp
    ring
  have h2 : (1 - (c - c') / (c + c')) / 2 * (a' / c' / ((a + a') / (c + c'))) =
      a' / (a + a') := by
    field_simp
    ring
  have h3 (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) : x / (a + a') *
      Real.log (x / y / ((a + a') / (c + c'))) =
        x / (a + a') * (Real.log (x / y) - Real.log ((a + a') / (c + c'))) := by
    rcases hx.eq_or_lt with rfl | hx
    · simp
    · rw [Real.log_div (by positivity) (by positivity)]
  have h4 := pinsker_binary (m' := (a - a') / (a + a')) (D := a / c / ((a + a') / (c + c')))
    (D' := a' / c' / ((a + a') / (c + c'))) hm (by positivity) (by positivity)
    (by rw [h1, h2, ← add_div, div_self h.ne']) (by rw [h1, h2, sub_div])
  rw [h1, h2, h3 a c ha hc, h3 a' c' ha' hc'] at h4
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 2 * (a + a'))
  calc _ = 2 * (a + a') * (((a - a') / (a + a') - (c - c') / (c + c')) ^ 2 / 2) := by ring
    _ ≤ _ := h5
    _ = _ := by
      field_simp
      ring

variable {K : ℕ} {w G : Record K → ℝ}

theorem mem_block_update {i : Fin K} {b : Bool} {ξ ξ' : Record K} :
    ξ' ∈ block (i.val + 1) (Function.update ξ i b) ↔ ξ' ∈ block i.val ξ ∧ ξ' i = b := by
  simp only [mem_block]
  refine ⟨fun h => ⟨fun l hl => ?_, ?_⟩, fun h l hl => ?_⟩
  · rw [← h l (hl.trans i.val.lt_succ_self), Function.update_of_ne fun h' => (h' ▸ hl).ne rfl]
  · rw [← h i i.val.lt_succ_self, Function.update_self]
  · rcases eq_or_ne l i with rfl | h'
    · rw [Function.update_self, h.2]
    · rw [Function.update_of_ne h', h.1 l (by have := Fin.val_ne_of_ne h'; lia)]

/-- A block splits by the next report. -/
theorem sum_split (i : Fin K) (f : Record K → ℝ) (ξ : Record K) : ∑ ξ' ∈ block i.val ξ, f ξ' =
    ∑ ξ' ∈ block (i.val + 1) (Function.update ξ i true), f ξ' +
      ∑ ξ' ∈ block (i.val + 1) (Function.update ξ i false), f ξ' := by
  rw [← Finset.sum_filter_add_sum_filter_not _ fun ξ' => ξ' i = true]
  congr 1 <;> refine Finset.sum_congr (Finset.ext fun ξ' => ?_) fun _ _ => rfl <;>
    simp only [Finset.mem_filter, mem_block_update, Bool.not_eq_true]

theorem sum_split_sign (i : Fin K) (f : Record K → ℝ) (ξ : Record K) :
    ∑ ξ' ∈ block i.val ξ, f ξ' * sign (ξ' i) =
      ∑ ξ' ∈ block (i.val + 1) (Function.update ξ i true), f ξ' -
        ∑ ξ' ∈ block (i.val + 1) (Function.update ξ i false), f ξ' := by
  rw [sum_split i, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun ξ' h => ?_ <;>
    rw [(mem_block_update.mp h).2] <;> simp [sign]

/-- The average of `G` over a block. -/
def average (w G : Record K → ℝ) (k : ℕ) (ξ : Record K) : ℝ :=
  (∑ ξ' ∈ block k ξ, w ξ' * G ξ') / ∑ ξ' ∈ block k ξ, w ξ'

/-- The change of the mean of the next report under the weight `G`. -/
def drift (w G : Record K → ℝ) (i : Fin K) (ξ : Record K) : ℝ :=
  (∑ ξ' ∈ block i.val ξ, w ξ' * G ξ' * sign (ξ' i)) / (∑ ξ' ∈ block i.val ξ, w ξ' * G ξ') -
    (∑ ξ' ∈ block i.val ξ, w ξ' * sign (ξ' i)) / ∑ ξ' ∈ block i.val ξ, w ξ'

theorem known_average (w G : Record K → ℝ) (k : ℕ) : Known k (average w G k) :=
  (known_block _).comp₂ (known_block _) (· / ·)

theorem known_drift (w G : Record K → ℝ) (i : Fin K) : Known i.val (drift w G i) :=
  ((known_block _).comp₂ (known_block _) (· / ·)).comp₂
    ((known_block _).comp₂ (known_block _) (· / ·)) (· - ·)

/-- A known factor leaves the sum over a block. -/
theorem sum_block_known {k : ℕ} {X : Record K → ℝ} (hX : Known k X) (f : Record K → ℝ)
    (ξ : Record K) : ∑ ξ' ∈ block k ξ, f ξ' * X ξ' = (∑ ξ' ∈ block k ξ, f ξ') * X ξ := by
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun ξ' h => by rw [hX ξ ξ' (mem_block.mp h)]

/-- One report of the tree. -/
theorem drift_step (hw : ∀ ξ, 0 < w ξ) (hG : ∀ ξ, 0 ≤ G ξ) (i : Fin K) (ξ : Record K) :
    ∑ ξ' ∈ block i.val ξ, w ξ' * G ξ' * drift w G i ξ' ^ 2 ≤
      ∑ ξ' ∈ block i.val ξ, (2 * (w ξ' * G ξ' * Real.log (average w G (i.val + 1) ξ')) -
        2 * (w ξ' * G ξ' * Real.log (average w G i.val ξ'))) := by
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub,
    sum_block_known ((known_drift w G i).comp (· ^ 2)),
    sum_block_known ((known_average w G i.val).comp Real.log),
    sum_split i fun ξ' => w ξ' * G ξ' * Real.log (average w G (i.val + 1) ξ'),
    sum_block_known ((known_average w G (i.val + 1)).comp Real.log),
    sum_block_known ((known_average w G (i.val + 1)).comp Real.log)]
  simp only [drift, average]
  rw [sum_split_sign, sum_split_sign, sum_split i (fun ξ' => w ξ' * G ξ'), sum_split i w]
  exact pinsker_split (Finset.sum_nonneg fun ξ' _ => mul_nonneg (hw ξ').le (hG ξ'))
    (Finset.sum_nonneg fun ξ' _ => mul_nonneg (hw ξ').le (hG ξ'))
    (Finset.sum_pos (fun ξ' _ => hw ξ') ⟨_, self_mem_block⟩)
    (Finset.sum_pos (fun ξ' _ => hw ξ') ⟨_, self_mem_block⟩)

/-- The total squared drift is bounded by the entropy of the kept event. -/
theorem sum_drift (hw : ∀ ξ, 0 < w ξ) (hG : ∀ ξ, 0 ≤ G ξ) (hG' : ∀ ξ, G ξ ≤ 1) :
    ∑ ξ, w ξ * G ξ * ∑ i, drift w G i ξ ^ 2 ≤
      2 * (∑ ξ, w ξ * G ξ) * Real.log ((∑ ξ, w ξ) / ∑ ξ, w ξ * G ξ) := by
  let e (k : ℕ) : ℝ := ∑ ξ, 2 * (w ξ * G ξ * Real.log (average w G k ξ))
  have h1 (i : Fin K) : ∑ ξ, w ξ * G ξ * drift w G i ξ ^ 2 ≤ e (i.val + 1) - e i.val := by
    refine (sum_le_of_block (drift_step hw hG i)).trans_eq ?_
    rw [Finset.sum_sub_distrib]
  have h2 : e K ≤ 0 := Finset.sum_nonpos fun ξ _ => by
    have h3 : average w G K ξ = G ξ := by
      rw [average, block_top, Finset.sum_singleton, Finset.sum_singleton,
        mul_div_cancel_left₀ _ (hw ξ).ne']
    rw [h3]
    have h4 := mul_nonneg (mul_nonneg (hw ξ).le (hG ξ)) (neg_nonneg.mpr
      (Real.log_nonpos (hG ξ) (hG' ξ)))
    linarith
  have h3 : e 0 = -(2 * (∑ ξ, w ξ * G ξ) * Real.log ((∑ ξ, w ξ) / ∑ ξ, w ξ * G ξ)) := by
    simp only [e, average, block_zero]
    rw [← Finset.mul_sum, ← Finset.sum_mul, ← inv_div (∑ ξ, w ξ), Real.log_inv]
    ring
  simp only [Finset.mul_sum (s := (univ : Finset (Fin K)))]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [Fin.sum_univ_eq_sum_range fun k => e (k + 1) - e k, Finset.sum_range_sub, h3]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report
end
