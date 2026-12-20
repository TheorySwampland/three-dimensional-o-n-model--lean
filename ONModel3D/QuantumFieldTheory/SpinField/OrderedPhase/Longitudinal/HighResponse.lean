module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.ResponseGap
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.CostDecay

/-! The order of choices in longitudinal-zero/sparse.md (3) and lines 62–72.
At fixed t choose the coarse level first. For each large clipping height
use the iterated limit in the finer level and only then remove the clip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory
open scoped Topology InnerProductSpace


namespace Longitudinal.Sparse

variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]

abbrev Signal (Ω : Type*) := ∀ n : ℕ, Ω → EuclideanSpace ℝ (Cell n)
abbrev CellOperator := ∀ n : ℕ, EuclideanSpace ℝ (Cell n) →ₗ[ℝ] EuclideanSpace ℝ (Cell n)

structure HighSignal (μ : ProbabilityMeasure Ω) (u : Signal Ω) (K : CellOperator) : Prop where
  continuous : ∀ n, Continuous (u n)
  symmetric : ∀ n, (K n).IsSymmetric
  positive : ∀ n v, 0 ≤ ⟪v,K n v⟫_ℝ
  mgf : ∀ n v, (∫ x, Real.exp ⟪v,u n x⟫_ℝ ∂μ.toMeasure) ≤ Real.exp (⟪v,K n v⟫_ℝ / 2)
  decay : Tendsto (fun p : ℕ × ℕ => cost (K p.2) (cellProjection p.2 p.1))
    (Filter.curry atTop atTop) (𝓝 0)

variable {μ : ProbabilityMeasure Ω} {u : Signal Ω} {K : CellOperator}
  {a t : ℝ} {B : ℕ → Ω → ℝ}

theorem tendsto_dyadic_side : Tendsto (fun n : ℕ => (2:ℝ)^n) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

def weightedResponse (μ : ProbabilityMeasure Ω) (B : ℕ → Ω → ℝ) (a t : ℝ)
    (n : ℕ) (v : Ω → EuclideanSpace ℝ (Cell n)) (h : (Cell n → Record) → ℝ) : ℝ :=
  ∫ x, B n x * response (t^2 / ((2:ℝ)^n)^2) a ((2:ℝ)^n) h (v x) ∂μ.toMeasure

theorem HighSignal.exists_coarse (H : HighSignal μ u K) (s : ℝ) :
    ∃ j : ℕ, ∀ᶠ n in atTop, (2*s)^2 * cost (K n) (cellProjection n j) ≤ 1/2 := by
  have ht := H.decay.const_mul ((2*s)^2)
  rw [mul_zero] at ht
  exact (eventually_curry_iff.mp
    (ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)))).exists

theorem HighSignal.exists_fine (H : HighSignal μ u K) (s M : ℝ) (j : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, j ≤ k ∧ ∀ᶠ n in atTop,
      responseGap s M (cost (K n) (cellProjection n k)) ((2:ℝ)^n) < ε := by
  have hr : Tendsto (fun p : ℕ × ℕ => (2:ℝ)^p.2) (Filter.curry atTop atTop) atTop :=
    tendsto_dyadic_side.comp (tendsto_snd.mono_left curry_le_prod)
  have ht := tendsto_responseGap s M H.decay hr
  exact ((eventually_ge_atTop j).and
    (eventually_curry_iff.mp (ht.eventually (gt_mem_nhds hε)))).exists

def LowResponse (μ : ProbabilityMeasure Ω) (B : ℕ → Ω → ℝ) (u : Signal Ω) (a t : ℝ) : Prop :=
  ∀ j : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    ∀ h : (Cell n → Record) → ℝ, (∀ ω, |h ω| ≤ 1) →
      |weightedResponse μ B a t n (fun x => cellProjection n j (u n x)) h| < ε

variable [CompactSpace Ω] [SecondCountableTopology Ω] [OpensMeasurableSpace Ω]

theorem uniform_response (H : HighSignal μ u K) (ha : a ∈ Set.Ioo 0 1)
    (hu : ∀ n x i, a + (2:ℝ)^n * u n x i ∈ Set.Icc 0 1)
    (hv : ∀ j n x i, a + (2:ℝ)^n * cellProjection n j (u n x) i ∈ Set.Icc 0 1)
    (hB : ∀ n, Measurable (B n))
    (hB₂ : ∀ n, Integrable (fun x => B n x ^ 2) μ.toMeasure)
    (hb : ∀ j, ∃ C : ℝ, ∀ᶠ n in atTop,
      2 * (∫ x, B n x ^ 2 ∂μ.toMeasure) +
        ∫ x, ‖cellProjection n j (u n x)‖^2 ∂μ.toMeasure ≤ C)
    (hl : LowResponse μ B u a t) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ h : (Cell n → Record) → ℝ, (∀ ω, |h ω| ≤ 1) →
      |weightedResponse μ B a t n (u n) h| < ε := by
  obtain ⟨j,hj⟩ := H.exists_coarse (intensity t a)
  obtain ⟨C,hC⟩ := hb j
  have he : 0 < ε/3 := by positivity
  obtain ⟨M,hM,hm⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((tendsto_id.const_div_atTop (2*C)).eventually (gt_mem_nhds he))).exists
  change 2*C/M < ε/3 at hm
  obtain ⟨k,hjk,hk⟩ := H.exists_fine (intensity t a) M j he
  have hpow : Tendsto (fun r : ℝ => r ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
  have hr := (hpow.comp tendsto_dyadic_side).eventually
    (eventually_ge_atTop (2 * intensity t a))
  filter_upwards [hj,hC,hk,hr,hl k _ he] with n hn hbound hgap hlarge hlow
  intro h hh
  have hc : (Fintype.card (Cell n) : ℝ) ≤ ((2:ℝ)^n)^3 := by
    rw [card_cell]
    norm_cast
  have hclip := (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hbound (by norm_num : (0:ℝ) ≤ 2)) hM.le).trans_lt hm
  rw [mul_div_assoc] at hclip
  refine (abs_response_gap_le μ.toMeasure (H.continuous n) (H.symmetric n) (H.positive n)
    (H.mgf n) (isProjection_cellProjection n j) (isProjection_cellProjection n k)
    (cellProjection_nested n hjk) ha (by positivity) hc hlarge (hu n) (hv k n) hM
    (hB n) (hB₂ n) hh hn).trans_lt ?_
  exact (add_lt_add (add_lt_add (hlow h hh) hclip) hgap).trans_eq (by ring)

end Longitudinal.Sparse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
