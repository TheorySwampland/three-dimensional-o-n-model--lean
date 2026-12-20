module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Posterior means for a finite record, longitudinal-zero/sparse.md, lines 83–87.
The record can have zero mass. The truncation estimate tests the conditional
second moment against a bounded part and the square of the tail. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

open MeasureTheory

variable {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

def mass (p : Ω → I → ℝ) (i : I) : ℝ := ∫ x, p x i ∂μ

def score (p : Ω → I → ℝ) (B : Ω → ℝ) (i : I) : ℝ := ∫ x, B x * p x i ∂μ

def estimate (p : Ω → I → ℝ) (B : Ω → ℝ) (i : I) : ℝ := score μ p B i / mass μ p i

variable [Fintype I] {p : Ω → I → ℝ} {B : Ω → ℝ}

omit [MeasurableSpace Ω] in
private theorem norm_prob_le_one (hn : ∀ x i, 0 ≤ p x i) (hs : ∀ x, ∑ i, p x i = 1)
    (x : Ω) (i : I) : ‖p x i‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (hn x i)]
  exact (Finset.single_le_sum (f := p x) (fun j _ => hn x j) (Finset.mem_univ i)).trans_eq (hs x)

variable (hp : ∀ i, Measurable (fun x => p x i)) (hn : ∀ x i, 0 ≤ p x i)
  (hs : ∀ x, ∑ i, p x i = 1)

include hp hn hs

private theorem integrable_mul_prob (hB : Integrable B μ) (i : I) :
    Integrable (fun x => B x * p x i) μ :=
  hB.mul_bdd (hp i).aestronglyMeasurable (ae_of_all _ fun x => norm_prob_le_one hn hs x i)

private theorem sum_integral_mul_prob (hB : Integrable B μ) :
    (∑ i, ∫ x, B x * p x i ∂μ) = ∫ x, B x ∂μ := by
  rw [← integral_finsetSum _ fun i _ => integrable_mul_prob μ hp hn hs hB i]
  simp_rw [← Finset.mul_sum, hs, mul_one]

variable [IsProbabilityMeasure μ]

private theorem integrable_prob (i : I) : Integrable (fun x => p x i) μ :=
  (integrable_const (1 : ℝ)).mono' (hp i).aestronglyMeasurable
    (ae_of_all _ fun x => norm_prob_le_one hn hs x i)

theorem mass_mul_estimate (B : Ω → ℝ) (i : I) :
    mass μ p i * estimate μ p B i = score μ p B i := by
  by_cases hz : mass μ p i = 0
  · have he := (integral_eq_zero_iff_of_nonneg (fun x => hn x i)
      (integrable_prob μ hp hn hs i)).mp hz
    rw [hz, zero_mul, score]
    symm
    apply integral_eq_zero_of_ae
    filter_upwards [he] with x hx
    change p x i = 0 at hx
    simp only [hx, mul_zero, Pi.zero_apply]
  · exact mul_div_cancel₀ _ hz

theorem exists_sum_abs_score (hB : Measurable B) (hB2 : Integrable (fun x => B x ^ 2) μ) :
    ∃ h : I → ℝ, (∀ i, |h i| ≤ 1) ∧
      (∑ i, |score μ p B i|) = ∫ x, B x * (∑ i, p x i * h i) ∂μ := by
  let h (i : I) : ℝ := if 0 ≤ score μ p B i then 1 else -1
  have hb := ((memLp_two_iff_integrable_sq hB.aestronglyMeasurable).mpr hB2).integrable
    (by norm_num)
  refine ⟨h, fun i => ?_, ?_⟩
  · unfold h
    split <;> simp
  · simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [integral_finsetSum _ fun i _ => (integrable_mul_prob μ hp hn hs hb i).mul_const (h i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_mul_const]
    change |score μ p B i| = score μ p B i * h i
    unfold h
    split
    · rename_i hx
      rw [abs_of_nonneg hx, mul_one]
    · rename_i hx
      rw [abs_of_neg (lt_of_not_ge hx), mul_neg_one]

private theorem mass_mul_estimate_sq_le (hb : Integrable B μ) (i : I)
    {D : Ω → ℝ} (hD : Integrable D μ)
    (hd : ∀ x, 2 * estimate μ p B i * B x - estimate μ p B i ^ 2 ≤ D x) :
    mass μ p i * estimate μ p B i ^ 2 ≤ ∫ x, D x * p x i ∂μ := by
  let e := estimate μ p B i
  have h₁ := (integrable_mul_prob μ hp hn hs hb i).const_mul (2 * e)
  have h₂ := (integrable_prob μ hp hn hs i).const_mul (e ^ 2)
  calc
    _ = ∫ x, 2 * e * (B x * p x i) - e ^ 2 * p x i ∂μ := by
      rw [integral_sub h₁ h₂, integral_const_mul, integral_const_mul]
      change mass μ p i * e ^ 2 = 2 * e * score μ p B i - e ^ 2 * mass μ p i
      rw [← mass_mul_estimate μ hp hn hs B i]
      unfold e
      ring
    _ ≤ _ := by
      refine integral_mono (h₁.sub h₂) (integrable_mul_prob μ hp hn hs hD i) fun x => ?_
      change 2 * e * (B x * p x i) - e ^ 2 * p x i ≤ D x * p x i
      rw [← mul_assoc, ← sub_mul]
      exact mul_le_mul_of_nonneg_right (hd x) (hn x i)

theorem sum_mass_mul_estimate_sq_le (hB : Measurable B)
    (hB2 : Integrable (fun x => B x ^ 2) μ) :
    (∑ i, mass μ p i * estimate μ p B i ^ 2) ≤ ∫ x, B x ^ 2 ∂μ := by
  have hb := ((memLp_two_iff_integrable_sq hB.aestronglyMeasurable).mpr hB2).integrable
    (by norm_num)
  refine le_trans ?_ (sum_integral_mul_prob μ hp hn hs hB2).le
  refine Finset.sum_le_sum fun i _ => mass_mul_estimate_sq_le μ hp hn hs hb i hB2 fun x => ?_
  linarith only [sq_nonneg (B x - estimate μ p B i)]

theorem sum_mass_mul_estimate_sq_le_tail (hB : Measurable B)
    (hB2 : Integrable (fun x => B x ^ 2) μ) {M : ℝ} (hM : 0 < M) :
    (∑ i, mass μ p i * estimate μ p B i ^ 2) ≤
      2 * M * (∑ i, |score μ p B i|) + 2 * ∫ x, if M < |B x| then B x ^ 2 else 0 ∂μ := by
  let T x := if M < |B x| then B x ^ 2 else 0
  have ht : Integrable T μ := by
    have hmeas : MeasurableSet {x | M < |B x|} :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp hB)
    refine (hB2.indicator hmeas).congr (ae_of_all _ fun x => ?_)
    simp only [T, Set.indicator, Set.mem_ofPred_eq]
  have hb := ((memLp_two_iff_integrable_sq hB.aestronglyMeasurable).mpr hB2).integrable
    (by norm_num)
  change _ ≤ _ + 2 * ∫ x, T x ∂μ
  rw [← sum_integral_mul_prob μ hp hn hs ht, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  let e := estimate μ p B i
  have hD : Integrable (fun x => 2 * M * |e| + 2 * T x) μ :=
    (integrable_const _).add (ht.const_mul 2)
  refine (mass_mul_estimate_sq_le μ hp hn hs hb i hD ?_).trans_eq ?_
  · intro x
    change 2 * e * B x - e ^ 2 ≤ 2 * M * |e| + 2 * T x
    unfold T
    split
    · linarith only [sq_nonneg (B x - e), sq_nonneg (B x), mul_nonneg hM.le (abs_nonneg e)]
    · rename_i hx
      have he : e * B x ≤ |e| * M :=
        (le_abs_self _).trans ((abs_mul _ _).trans_le
          (mul_le_mul_of_nonneg_left (le_of_not_gt hx) (abs_nonneg e)))
      linarith only [he, sq_nonneg e]
  · simp_rw [add_mul, mul_assoc (2 : ℝ) (T _)]
    rw [integral_add ((integrable_prob μ hp hn hs i).const_mul _)
      ((integrable_mul_prob μ hp hn hs ht i).const_mul _), integral_const_mul, integral_const_mul]
    have hm : 0 ≤ mass μ p i := integral_nonneg fun x => hn x i
    change 2 * M * |e| * mass μ p i + _ = _
    rw [← mass_mul_estimate μ hp hn hs B i, abs_mul, abs_of_nonneg hm]
    unfold e
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end
