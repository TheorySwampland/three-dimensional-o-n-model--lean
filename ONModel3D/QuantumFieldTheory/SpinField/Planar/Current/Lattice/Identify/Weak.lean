module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Cell

/-!
# Weak limits of functions of a threshold record

The function of the record may vary along the sequence. It takes values
on a finite set, so pointwise convergence is enough.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify

open Filter MeasureTheory
open StatisticalMechanics.Stiffness.Orbit (integrable_of_sq tendsto_integral_of_sq
  integral_sq_le_of_tendsto)
open scoped Topology BoundedContinuousFunction

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {P : ℕ → ProbabilityMeasure X} {Q : ProbabilityMeasure X} {j : ℕ} {t : Fin j → X → ℝ}
    {c : Fin j → ℝ} {q : X → ℝ} {B : ℝ}

private theorem weighted {w : X → ℝ} (hw : Continuous w) {N : ℝ}
    (hw₀ : ∀ x, 0 ≤ w x ∧ w x ≤ N) {μ : Measure X} [IsFiniteMeasure μ]
    (hi : Integrable (fun x => q x ^ 2) μ) (hB : ∫ x, q x ^ 2 ∂μ ≤ B) {η : ℝ} (hη : 0 < η) :
    ∫ x, w x * |q x| ∂μ ≤ η * B + N / η * ∫ x, w x ∂μ := by
  have hwi : Integrable w μ := Integrable.of_bound hw.aestronglyMeasurable N
    (.of_forall fun x => by rw [Real.norm_of_nonneg (hw₀ x).1]; exact (hw₀ x).2)
  have hp (x : X) : w x * |q x| ≤ η * q x ^ 2 + N / η * w x := by
    have h₁ : w x * w x ≤ N * w x := mul_le_mul_of_nonneg_right (hw₀ x).2 (hw₀ x).1
    have h₂ := sq_nonneg (η * |q x| - w x / 2)
    have h₃ : w x * |q x| * η ≤ (η * q x ^ 2 + N / η * w x) * η := by
      have he : (η * q x ^ 2 + N / η * w x) * η = η ^ 2 * |q x| ^ 2 + N * w x := by
        rw [sq_abs]
        field_simp
      rw [he]
      nlinarith [mul_self_nonneg (w x)]
    exact le_of_mul_le_mul_right h₃ hη
  have hr : Integrable (fun x => η * q x ^ 2 + N / η * w x) μ :=
    (hi.const_mul η).add (hwi.const_mul _)
  refine (integral_mono_of_nonneg (.of_forall fun x => mul_nonneg (hw₀ x).1 (abs_nonneg _)) hr
    (.of_forall hp)).trans ?_
  rw [integral_add (hi.const_mul η) (hwi.const_mul _), integral_const_mul, integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hB hη.le) le_rfl

private theorem replace_cell (ht : ∀ i, Continuous (t i)) (hq : Continuous q)
    {μ : Measure X} [IsFiniteMeasure μ] (hi : Integrable (fun x => q x ^ 2) μ)
    (hB : ∫ x, q x ^ 2 ∂μ ≤ B) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) (s : Fin j → Bool) :
    |∫ x, cellSharp t c s x * q x ∂μ - ∫ x, cellSoft δ t c s x * q x ∂μ| ≤
      η * B + j / η * ∫ x, rim δ t c x ∂μ := by
  have h₀ := integrable_of_sq hq hi
  have h₁ : Integrable (fun x => cellSharp t c s x * q x) μ :=
    h₀.bdd_mul (c := 1) (cellSharp_measurable ht s).aestronglyMeasurable (.of_forall fun x => by
      rw [cellSharp_eq]
      split <;> simp)
  have h₂ : Integrable (fun x => cellSoft δ t c s x * q x) μ :=
    h₀.bdd_mul (c := 1) (cellSoft_continuous ht δ s).aestronglyMeasurable (.of_forall fun x => by
      rw [Real.norm_of_nonneg (cell_unit δ s x).1]
      exact (cell_unit δ s x).2)
  have hr : Integrable (fun x => rim δ t c x * |q x|) μ :=
    h₀.abs.bdd_mul (c := j) (rim_continuous ht δ).aestronglyMeasurable (.of_forall fun x => by
      rw [Real.norm_of_nonneg (rim_bound hδ x).1]
      exact (rim_bound hδ x).2)
  rw [← integral_sub h₁ h₂]
  refine (abs_integral_le_integral_abs.trans (integral_mono (h₁.sub h₂).abs hr fun x => ?_)).trans
    (weighted (rim_continuous ht δ) (fun x => rim_bound hδ x) hi hB hη)
  change |cellSharp t c s x * q x - cellSoft δ t c s x * q x| ≤ _
  rw [← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (cell_error hδ s x) (abs_nonneg _)

theorem cell_limit (h : Tendsto P atTop (𝓝 Q)) (ht : ∀ i, Continuous (t i))
    (hc : ∀ i, Q.toMeasure {x | t i x = c i} = 0) (hq : Continuous q)
    (hi : ∀ k, Integrable (fun x => q x ^ 2) (P k).toMeasure)
    (hB : ∀ k, ∫ x, q x ^ 2 ∂(P k).toMeasure ≤ B) (s : Fin j → Bool) :
    Tendsto (fun k => ∫ x, cellSharp t c s x * q x ∂(P k).toMeasure) atTop
      (𝓝 (∫ x, cellSharp t c s x * q x ∂Q.toMeasure)) := by
  obtain ⟨hiQ, hBQ⟩ := integral_sq_le_of_tendsto h hq hi hB
  have hB₀ : 0 ≤ B := (integral_nonneg fun x => sq_nonneg _).trans hBQ
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let η := ε / (8 * (B + 1))
  have hη : 0 < η := by unfold η; positivity
  have hηB : η * B ≤ ε / 8 := by
    unfold η
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hrim := (rim_limit (t := t) (c := c) (Q := Q) ht hc).const_mul (j / η)
  rw [mul_zero] at hrim
  obtain ⟨n, hn⟩ := (hrim.eventually_lt_const (show 0 < ε / 8 by positivity)).exists
  let δ : ℝ := 1 / ((n : ℝ) + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  let R : X →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (rim δ t c)
    (rim_continuous ht δ) j fun x => by
      rw [Real.norm_of_nonneg (rim_bound hδ x).1]
      exact (rim_bound hδ x).2
  have hR := ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h R).const_mul
    (j / η)).eventually_lt_const hn
  have hsq (x : X) : (cellSoft δ t c s x * q x) ^ 2 ≤ q x ^ 2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (cell_unit δ s x).1 (cell_unit δ s x).2)
  have hsc : Continuous fun x => cellSoft δ t c s x * q x := (cellSoft_continuous ht δ s).mul hq
  have hsi (k : ℕ) : Integrable (fun x => (cellSoft δ t c s x * q x) ^ 2) (P k).toMeasure :=
    (hi k).mono' (hsc.pow 2).aestronglyMeasurable (.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hsq x)
  have hS := tendsto_integral_of_sq h hsc hsi fun k =>
    (integral_mono (hsi k) (hi k) hsq).trans (hB k)
  filter_upwards [hR, Metric.tendsto_nhds.mp hS (ε / 4) (by positivity)] with k h₁ h₂
  have e₁ := replace_cell (c := c) ht hq (hi k) (hB k) hη hδ s
  have e₂ := replace_cell (c := c) ht hq hiQ hBQ hη hδ s
  have h₁' : (j / η) * ∫ x, rim δ t c x ∂(P k).toMeasure < ε / 8 := h₁
  have hn' : (j / η) * ∫ x, rim δ t c x ∂Q.toMeasure < ε / 8 := hn
  rw [Real.dist_eq, abs_lt] at h₂ ⊢
  rw [abs_le] at e₁ e₂
  constructor <;> linarith [e₁.1, e₁.2, e₂.1, e₂.2, h₂.1, h₂.2]

omit [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem record_sum (g : (Fin j → Bool) → ℝ) (x : X) :
    g (record t c x) * q x = ∑ s, g s * (cellSharp t c s x * q x) := by
  simp only [cellSharp_eq, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

theorem record_limit (h : Tendsto P atTop (𝓝 Q)) (ht : ∀ i, Continuous (t i))
    (hc : ∀ i, Q.toMeasure {x | t i x = c i} = 0) (hq : Continuous q)
    (hi : ∀ k, Integrable (fun x => q x ^ 2) (P k).toMeasure)
    (hB : ∀ k, ∫ x, q x ^ 2 ∂(P k).toMeasure ≤ B)
    {g : ℕ → (Fin j → Bool) → ℝ} {g₀ : (Fin j → Bool) → ℝ}
    (hg : ∀ s, Tendsto (fun k => g k s) atTop (𝓝 (g₀ s))) :
    Tendsto (fun k => ∫ x, g k (record t c x) * q x ∂(P k).toMeasure) atTop
      (𝓝 (∫ x, g₀ (record t c x) * q x ∂Q.toMeasure)) := by
  have hcell {μ : Measure X} [IsFiniteMeasure μ] (hi : Integrable (fun x => q x ^ 2) μ)
      (s : Fin j → Bool) : Integrable (fun x => cellSharp t c s x * q x) μ :=
    (integrable_of_sq hq hi).bdd_mul (c := 1) (cellSharp_measurable ht s).aestronglyMeasurable
      (.of_forall fun x => by
        rw [cellSharp_eq]
        split <;> simp)
  have he {μ : Measure X} [IsFiniteMeasure μ] (hi : Integrable (fun x => q x ^ 2) μ)
      (f : (Fin j → Bool) → ℝ) : ∫ x, f (record t c x) * q x ∂μ =
        ∑ s, f s * ∫ x, cellSharp t c s x * q x ∂μ := by
    simp only [record_sum]
    rw [integral_finsetSum _ fun s _ => (hcell hi s).const_mul _]
    simp only [integral_const_mul]
  rw [he (integral_sq_le_of_tendsto h hq hi hB).1]
  simp only [fun k => he (hi k) (g k)]
  exact tendsto_finsetSum _ fun s _ => (hg s).mul (cell_limit h ht hc hq hi hB s)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify
end
