module

public import ONModel3D.StatisticalMechanics.Stiffness.Shell.White
public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Drift
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! The conditional mean of the current is the divergence of a random field which
has bounded moments of every order, uniformly in the number of the scales, up to
a small mean, continuity/scalar-variance/shell.md (15). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell

open MeasureTheory
open Color (IsAligned)
open Mark (Axes)
open Stiffness.Compact (Moderate)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped ENNReal

section Field

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Site → Ω → ℝ}

theorem bounded_moment {f : Ω → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ ω, |f ω| ≤ B) (q : ℕ) :
    Integrable (fun ω => |f ω| ^ q) μ :=
  Integrable.of_bound (hf.abs.pow_const q).aestronglyMeasurable (B ^ q) (.of_forall fun ω => by
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) q)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB ω) q)

/-- Even moments of a bounded function bound all moments. -/
theorem moderate_of_even {f : Ω → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ ω, |f ω| ≤ B) {m : ℕ → ℝ}
    (h : ∀ n, ∫ ω, f ω ^ (2 * n) ∂μ ≤ m n) : Moderate μ (fun n => 1 + m n) f := by
  refine ⟨hf.aestronglyMeasurable, bounded_moment hf hB, fun q => ?_⟩
  have h1 (ω : Ω) : |f ω| ^ q ≤ 1 + f ω ^ (2 * q) := by
    rw [← (even_two_mul q).pow_abs, mul_comm 2 q, pow_mul]
    nlinarith [sq_nonneg (|f ω| ^ q - 1), pow_nonneg (abs_nonneg (f ω)) q]
  have h2 : Integrable (fun ω => f ω ^ (2 * q)) μ := by
    simpa only [(even_two_mul q).pow_abs] using bounded_moment (μ := μ) hf hB (2 * q)
  refine (integral_mono (bounded_moment hf hB q) ((integrable_const 1).add h2) h1).trans ?_
  change ∫ ω, (1 + f ω ^ (2 * q)) ∂μ ≤ _
  rw [integral_add (integrable_const 1) h2, integral_const, probReal_univ, one_smul]
  exact add_le_add le_rfl (h q)

omit [MeasurableSpace Ω] in
theorem sum_bounded {ι : Type*} (I : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i, ∃ B, ∀ ω, |f i ω| ≤ B) :
    ∃ B, ∀ ω, |∑ i ∈ I, f i ω| ≤ B := by
  choose B hB using hf
  exact ⟨∑ i ∈ I, B i, fun ω => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => hB i ω)⟩

omit [IsProbabilityMeasure μ] in
theorem IsWhite.stream_measurable (h : IsWhite μ F) (v : Fin 3 → ℕ) (k : Fin 3) (x : Site) :
    Measurable (fun ω => stream v k (fun x => F x ω) x) ∧
      ∃ B, ∀ ω, |stream v k (fun x => F x ω) x| ≤ B := by
  obtain ⟨B, hB⟩ := h.bound
  obtain ⟨K, hK⟩ := sum_bounded (Finset.range (v k) ×ˢ grid v)
    (f := fun i ω => F (x + (i.1 + 1 : ℕ) • (Pi.single k 1 : Site) + i.2) ω) fun i => ⟨B, hB _⟩
  refine ⟨((Finset.measurable_fun_sum _ fun i _ => h.measurable _).neg).div_const _,
    K / |2 * ((∏ j, v j : ℕ) : ℝ)|, fun ω => ?_⟩
  rw [stream, abs_div, abs_neg]
  exact div_le_div_of_nonneg_right (hK ω) (abs_nonneg _)

omit [IsProbabilityMeasure μ] in
theorem IsWhite.pool_measurable (h : IsWhite μ F) (v : Fin 3 → ℕ) (x : Site) :
    Measurable (fun ω => pool v (fun x => F x ω) x) ∧
      ∃ B, ∀ ω, |pool v (fun x => F x ω) x| ≤ B := by
  obtain ⟨B, hB⟩ := h.bound
  obtain ⟨K, hK⟩ := sum_bounded (grid v) (f := fun z ω => F (x + z) ω) fun i => ⟨B, hB _⟩
  refine ⟨(Finset.measurable_fun_sum _ fun i _ => h.measurable _).div_const _,
    K / |((∏ j, v j : ℕ) : ℝ)|, fun ω => ?_⟩
  rw [pool, abs_div]
  exact div_le_div_of_nonneg_right (hK ω) (abs_nonneg _)

theorem IsWhite.exists_field (h : IsWhite μ F) : ∃ m : ℕ → ℝ, ∀ (M : ℕ) (k : Fin 3) (x : Site),
    Moderate μ m fun ω => potentialField M k (fun x => F x ω) x := by
  choose C hC hm using h.moment
  let r : ℝ := √(1/2)
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr1 : r < 1 := by
    rw [Real.sqrt_lt' one_pos]
    norm_num
  let W : ℝ≥0∞ := ∑' m : ℕ, ENNReal.ofReal (r ^ m)
  have hW : W ≠ ⊤ := (summable_geometric_of_lt_one hr0.le hr1).tsum_ofReal_lt_top.ne
  let K (n : ℕ) : ℝ := 1 + (ENNReal.ofReal (C n) * W ^ (2 * n)).toReal
  refine ⟨fun n => 1 + K n, fun M k x => ?_⟩
  let G (m : ℕ) (ω : Ω) : ℝ := stream (side m k) k (fun x => F x ω) x
  have hG (m : ℕ) := h.stream_measurable (side m k) k x
  obtain ⟨B, hB⟩ := sum_bounded (Finset.range M) (f := G) fun m => (hG m).2
  have hf : Measurable fun ω => potentialField M k (fun x => F x ω) x :=
    Finset.measurable_fun_sum _ fun m _ => (hG m).1
  refine moderate_of_even hf hB fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [mul_zero, pow_zero, integral_const, probReal_univ, one_smul, K]
    exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  have h2n : (1:ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * n)
  let H (m : ℕ) (ω : Ω) : ℝ≥0∞ := if m < M then ‖G m ω‖ₑ else 0
  have hH (m : ℕ) : AEMeasurable (H m) μ := by
    simp only [H]
    split_ifs
    · exact (hG m).1.aemeasurable.eNorm
    · exact aemeasurable_const
  have hev (y : ℝ) : ‖y‖ₑ ^ (2 * n) = ENNReal.ofReal (y ^ (2 * n)) := by
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), (even_two_mul n).pow_abs]
  have hint {f : Ω → ℝ} (hf : Measurable f) (hB : ∃ B, ∀ ω, |f ω| ≤ B) :
      ∫⁻ ω, ‖f ω‖ₑ ^ (2 * n) ∂μ = ENNReal.ofReal (∫ ω, f ω ^ (2 * n) ∂μ) := by
    obtain ⟨B, hB⟩ := hB
    have h2 : Integrable (fun ω => f ω ^ (2 * n)) μ := by
      simpa only [(even_two_mul n).pow_abs] using bounded_moment (μ := μ) hf hB (2 * n)
    rw [ofReal_integral_eq_lintegral_ofReal h2 (.of_forall fun ω => (even_two_mul n).pow_nonneg _)]
    exact lintegral_congr fun ω => hev _
  have h1 (m : ℕ) : ∫⁻ ω, H m ω ^ ((2 * n : ℕ) : ℝ) ∂μ ≤
      ENNReal.ofReal (C n) * ENNReal.ofReal (r ^ m) ^ ((2 * n : ℕ) : ℝ) := by
    simp only [H, ENNReal.rpow_natCast]
    split_ifs
    · rw [hint (hG m).1 (hG m).2, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (hC n)]
      refine ENNReal.ofReal_le_ofReal ((stream_moment (hC n) (hm n) m k x).trans (le_of_eq ?_))
      rw [← pow_mul, ← pow_mul, mul_left_comm m 2 n, pow_mul r 2, Real.sq_sqrt (by norm_num)]
    · simp [show n ≠ 0 by omega]
  have h2 := lintegral_tsum_rpow hH h2n
    (fun m => (ENNReal.ofReal_pos.mpr (pow_pos hr0 m)).ne') (fun m => ENNReal.ofReal_ne_top) h1
  have h3 (ω : Ω) : ‖potentialField M k (fun x => F x ω) x‖ₑ ≤ ∑' m, H m ω := by
    refine (eNorm_sum_le _ _).trans ((le_of_eq ?_).trans (sum_le_tsum (Finset.range M)))
    exact Finset.sum_congr rfl fun m hm => (ite_eq_left (Finset.mem_range.mp hm)).symm
  have h4 : ENNReal.ofReal (∫ ω, potentialField M k (fun x => F x ω) x ^ (2 * n) ∂μ) ≤
      ENNReal.ofReal (C n) * W ^ (2 * n) := by
    rw [← hint hf ⟨B, hB⟩]
    refine (lintegral_mono fun ω => pow_le_pow_left' (h3 ω) (2 * n)).trans ?_
    simpa only [ENNReal.rpow_natCast] using h2
  have h5 : ENNReal.ofReal (C n) * W ^ (2 * n) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hW)
  exact ((ENNReal.ofReal_le_iff_le_toReal h5).mp h4).trans (le_add_of_nonneg_left zero_le_one)

theorem IsWhite.exists_rest (h : IsWhite μ F) : ∃ m : ℕ → ℝ, ∀ (M l : ℕ) (x : Site), 1 ≤ l →
    l ≤ 2 ^ M → Moderate μ m fun ω => (l:ℝ) * pool (side M 0) (fun x => F x ω) x := by
  choose C hC hm using h.moment
  refine ⟨fun n => 1 + C n, fun M l x hl hM => ?_⟩
  obtain ⟨h1, B, hB⟩ := h.pool_measurable (side M 0) x
  refine moderate_of_even (h1.const_mul _) (B := l * B) (fun ω => ?_) fun n =>
    pool_moment (hC n) (hm n) hl hM x
  rw [abs_mul, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left (hB ω) (Nat.cast_nonneg l)

end Field

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem unit_mul {a b : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) : a * b ∈ Set.Icc 0 1 :=
  ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_left hb.1 ha.2).trans hb.2⟩

/-- The conditional means of the currents in one direction. -/
theorem isWhite_drift (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) (k : Fin 3) :
    IsWhite ν.toMeasure fun x => drift β E (x, k) := by
  refine ⟨fun x => measurable_drift hβ.le E (x, k), ⟨β * 1, fun x σ => ?_⟩, fun n => ?_⟩
  · have hp := Compact.height_mem hβ.le E.norm_p σ
    have hq := Compact.height_mem hβ.le E.norm_q σ
    have h1 := unit_mul (hp x) (hq (target (x, k)))
    have h2 := unit_mul (hq x) (hp (target (x, k)))
    rw [drift, abs_mul, abs_of_pos hβ]
    exact mul_le_mul_of_nonneg_left (abs_sub_le_iff.mpr ⟨by linarith [h1.2, h2.1],
      by linarith [h2.2, h1.1]⟩) hβ.le
  · obtain ⟨C, hC, h⟩ := exists_drift_moment hβ hν ha n
    refine ⟨C, hC, fun P b => ?_⟩
    have h1 := h (P.map ⟨fun x => (x, k), fun x y h => (Prod.ext_iff.mp h).1⟩) fun e => b e.1
    simp only [Finset.sum_map] at h1
    exact h1

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell
end
