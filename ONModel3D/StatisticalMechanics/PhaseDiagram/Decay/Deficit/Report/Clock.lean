module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Mass
import Mathlib.Tactic.FieldSimp

/-! The adjoint estimate for sequential clocks, non-gaussianity/discovery/tilt/clock.md (2)
and positive/active.md (2). Every step has a share of the unit time of its site, and the
square of its gain times the weighted row sum of the covariance is at most `u` times this
share. The reading may use the whole record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report

open MeasureTheory Finset

variable {V Ω : Type} {K k l : ℕ} [MeasurableSpace Ω] {P : Protocol V K} {q : V → Ω → ℝ}
  {μ : Measure Ω} {F : Record K → Ω → ℝ} {A : Finset V} {I : Finset (Fin K)}
  {w : V → ℝ} {χ : Fin K → ℝ} {u : ℝ}

/-- The steps `I` read sites of `A` with the weights `w`, the step `i` uses the share `χ i` of
the time of its site, and the gains respect the row sums of the covariance. -/
structure Clock (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω) (A : Finset V)
    (I : Finset (Fin K)) (w : V → ℝ) (χ : Fin K → ℝ) (u : ℝ) : Prop where
  site : ∀ i ∈ I, P.site i ∈ A
  weight : ∀ x ∈ A, 0 < w x
  share : ∀ i ∈ I, 0 < χ i
  total : ∀ x ∈ A, ∀ J ⊆ I, (∀ i ∈ J, P.site i = x) → ∑ i ∈ J, χ i ≤ 1
  gain : ∀ i ∈ I, ∀ ξ, P.gain i ξ ^ 2 *
    ∑ y ∈ A, w y * P.cov q μ i.val (q (P.site i)) (q y) ξ ≤ u * (χ i * w (P.site i))

variable [IsProbabilityMeasure μ]

/-- Two centred signals with known coefficients leave the covariance at the later time. -/
theorem Protocol.pair_eq (hq : Regular q μ) {i j : ℕ} (hki : k ≤ i) (hij : i ≤ j) {x y : V}
    {a b : Record K → ℝ} (ha : Known i a) (hb : Known j b) (ξ : Record K) :
    P.cond q μ k (fun ξ ω => a ξ * P.centre q μ i x ξ ω * (b ξ * P.centre q μ j y ξ ω)) ξ =
      P.cond q μ k (fun ξ _ => a ξ * b ξ * P.cov q μ j (q x) (q y) ξ) ξ := by
  have h1 : (fun ξ ω => a ξ * P.centre q μ i x ξ ω * (b ξ * P.centre q μ j y ξ ω)) =
      fun ξ ω => a ξ * b ξ * (P.centre q μ i x ξ ω * P.centre q μ j y ξ ω) := by
    funext ξ ω
    ring
  rw [h1, ← P.cond_tower hq (hki.trans hij) ((ha.mono hij).comp₂ hb (· * ·))]
  refine P.cond_congr fun η _ _ => ?_
  rw [P.cond_pair hq hij]

/-- Half of the row term which the step `i` receives from the step `j`. -/
def Protocol.row (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω) (k : ℕ) (w : V → ℝ)
    (χ : Fin K → ℝ) (a : Fin K → Record K → ℝ) (ξ : Record K) (i j : Fin K) : ℝ :=
  P.cond q μ k (fun ξ _ => a i ξ ^ 2 * (χ j * w (P.site j) / (χ i * w (P.site i))) *
    P.cov q μ i.val (q (P.site i)) (q (P.site j)) ξ) ξ / 2

theorem Protocol.pair_row (hq : Regular q μ) (hA : Attractive P q μ A)
    (hc : Clock P q μ A I w χ u) {a : Fin K → Record K → ℝ} (ha : ∀ i, Known i.val (a i))
    {i j : Fin K} (hi : i ∈ I) (hj : j ∈ I) (hki : k ≤ i.val) (hij : i.val ≤ j.val)
    (ξ : Record K) :
    P.cond q μ k (fun ξ ω => a i ξ * P.centre q μ i.val (P.site i) ξ ω *
      (a j ξ * P.centre q μ j.val (P.site j) ξ ω)) ξ ≤
        P.row q μ k w χ a ξ i j + P.row q μ k w χ a ξ j i := by
  have hi' := mul_pos (hc.share i hi) (hc.weight _ (hc.site i hi))
  have hj' := mul_pos (hc.share j hj) (hc.weight _ (hc.site j hj))
  set r := χ j * w (P.site j) / (χ i * w (P.site i)) with hr
  have hr0 : 0 < r := div_pos hj' hi'
  have hr1 : χ i * w (P.site i) / (χ j * w (P.site j)) = r⁻¹ := (inv_div _ _).symm
  rw [P.pair_eq hq hki hij (ha i) (ha j)]
  have h1 : P.cond q μ k (fun ξ _ => a i ξ ^ 2 * r *
      P.cov q μ j.val (q (P.site i)) (q (P.site j)) ξ) ξ ≤
        P.cond q μ k (fun ξ _ => a i ξ ^ 2 * r *
          P.cov q μ i.val (q (P.site i)) (q (P.site j)) ξ) ξ := by
    have h2 := P.cond_tower (k := k) (l := i.val) (ξ := ξ) hq hki
      (Φ := fun ξ _ => P.cov q μ j.val (q (P.site i)) (q (P.site j)) ξ)
      ((ha i).comp fun t => t ^ 2 * r)
    rw [← h2]
    refine P.cond_mono hq (fun _ => integrable_const _) (fun _ => integrable_const _)
      fun η _ => mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sq_nonneg _) hr0.le)
    exact P.cov_antitone hq (hq.integrable _) (hq.integrable _)
      (hq.integrable_mul _ (hq.integrable _)) hij j.isLt.le (fun m ξ =>
        mul_nonneg (hA.site _ (hc.site i hi) m ξ) (hA.site _ (hc.site j hj) m ξ)) η
  have h3 : P.cond q μ k (fun ξ _ => a i ξ * a j ξ *
      P.cov q μ j.val (q (P.site i)) (q (P.site j)) ξ) ξ ≤
        P.cond q μ k (fun ξ _ => 2⁻¹ * (a i ξ ^ 2 * r *
          P.cov q μ j.val (q (P.site i)) (q (P.site j)) ξ) + 2⁻¹ * (a j ξ ^ 2 * r⁻¹ *
            P.cov q μ j.val (q (P.site j)) (q (P.site i)) ξ)) ξ := by
    refine P.cond_mono hq (fun _ => integrable_const _) (fun _ => integrable_const _)
      fun η _ => ?_
    have h4 := hA.pair _ (hc.site i hi) _ (hc.site j hj) j.val η
    have h5 : a i η * a j η ≤ 2⁻¹ * (a i η ^ 2 * r + a j η ^ 2 * r⁻¹) := by
      have h6 : 2⁻¹ * (a i η ^ 2 * r + a j η ^ 2 * r⁻¹) - a i η * a j η =
          2⁻¹ * r⁻¹ * (a i η * r - a j η) ^ 2 := by
        field_simp
        ring
      have h7 : 0 ≤ 2⁻¹ * r⁻¹ * (a i η * r - a j η) ^ 2 := by positivity
      linarith
    rw [P.cov_comm (q (P.site j))]
    have h8 := mul_le_mul_of_nonneg_right h5 h4
    linarith
  rw [P.cond_add hq (fun _ => integrable_const _) (fun _ => integrable_const _),
    P.cond_smul, P.cond_smul] at h3
  simp only [Protocol.row]
  rw [← hr, hr1]
  linarith

/-- The mean square of a sum of centred signals along the clock. -/
theorem Protocol.clock_le (hq : Regular q μ) (hA : Attractive P q μ A)
    (hc : Clock P q μ A I w χ u) (hk : ∀ i ∈ I, k ≤ i.val) {b : Fin K → Record K → ℝ}
    (hb : ∀ i, Known i.val (b i)) (ξ : Record K) :
    P.cond q μ k (fun ξ ω => (∑ i ∈ I, b i ξ * P.gain i ξ *
      P.centre q μ i.val (P.site i) ξ ω) ^ 2) ξ ≤
        u * ∑ i ∈ I, P.cond q μ k (fun ξ _ => b i ξ ^ 2) ξ := by
  classical
  let a (i : Fin K) (ξ : Record K) : ℝ := b i ξ * P.gain i ξ
  have ha (i : Fin K) : Known i.val (a i) := (hb i).comp₂ (P.adapted i) (· * ·)
  have hi (i j : Fin K) (ξ : Record K) : Integrable (fun ω =>
      a i ξ * P.centre q μ i.val (P.site i) ξ ω *
        (a j ξ * P.centre q μ j.val (P.site j) ξ ω)) μ := by
    refine ((P.integrable_pair hq i.val j.val (P.site i) (P.site j) ξ).const_mul
      (a i ξ * a j ξ)).congr (ae_of_all _ fun ω => ?_)
    ring
  have h1 : P.cond q μ k (fun ξ ω => (∑ i ∈ I, a i ξ *
      P.centre q μ i.val (P.site i) ξ ω) ^ 2) ξ ≤
        ∑ i ∈ I, ∑ j ∈ I, (P.row q μ k w χ a ξ i j + P.row q μ k w χ a ξ j i) := by
    simp only [sq, Finset.sum_mul_sum]
    rw [P.cond_sum hq _ fun i _ ξ => integrable_finsetSum _ fun j _ => hi i j ξ]
    refine Finset.sum_le_sum fun i hi' => ?_
    rw [P.cond_sum hq _ fun j _ ξ => hi i j ξ]
    refine Finset.sum_le_sum fun j hj => ?_
    rcases le_total i.val j.val with h | h
    · exact P.pair_row hq hA hc ha hi' hj (hk i hi') h ξ
    · rw [add_comm]
      refine (P.cond_congr fun ξ' _ ω => ?_).trans_le
        (P.pair_row hq hA hc ha hj hi' (hk j hj) h ξ)
      ring
  refine h1.trans ?_
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => P.row q μ k w χ a ξ j i), ← two_mul, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi' => ?_
  have hp := mul_pos (hc.share i hi') (hc.weight _ (hc.site i hi'))
  simp only [Protocol.row]
  rw [← Finset.sum_div, mul_div_cancel₀ _ two_ne_zero,
    ← P.cond_sum hq _ fun _ _ _ => integrable_const _, ← P.cond_smul]
  refine P.cond_mono hq (fun _ => integrable_const _) (fun _ => integrable_const _)
    fun η _ => ?_
  have h2 : ∑ j ∈ I, χ j * (w (P.site j) * P.cov q μ i.val (q (P.site i)) (q (P.site j)) η) ≤
      ∑ y ∈ A, w y * P.cov q μ i.val (q (P.site i)) (q y) η := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := P.site) hc.site]
    refine Finset.sum_le_sum fun y hy => ?_
    have h3 : ∑ j ∈ I with P.site j = y, χ j * (w (P.site j) *
        P.cov q μ i.val (q (P.site i)) (q (P.site j)) η) = (∑ j ∈ I with P.site j = y, χ j) *
          (w y * P.cov q μ i.val (q (P.site i)) (q y) η) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
    rw [h3]
    exact mul_le_of_le_one_left (mul_nonneg (hc.weight y hy).le
      (hA.pair _ (hc.site i hi') y hy i.val η))
      (hc.total y hy _ (Finset.filter_subset _ _) fun j hj => (Finset.mem_filter.mp hj).2)
  have h4 : ∑ j ∈ I, a i η ^ 2 * (χ j * w (P.site j) / (χ i * w (P.site i))) *
      P.cov q μ i.val (q (P.site i)) (q (P.site j)) η = b i η ^ 2 * (P.gain i η ^ 2 *
        ∑ j ∈ I, χ j * (w (P.site j) * P.cov q μ i.val (q (P.site i)) (q (P.site j)) η)) /
          (χ i * w (P.site i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [a]
    ring
  rw [h4, div_le_iff₀ hp]
  have h5 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h2
    (sq_nonneg (P.gain i η))).trans (hc.gain i hi' η)) (sq_nonneg (b i η))
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report
end
