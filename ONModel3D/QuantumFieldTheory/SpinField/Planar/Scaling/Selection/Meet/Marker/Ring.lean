module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker.Jensen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker.Product

/-! Recover sphere readings from last-ring forecasts and bound the
second moments of every subword. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker

open Filter Finset

open MeasureTheory

variable {Ω : Type*} {I : Type} {Y O : I → MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {V : I → Ω → ℝ} {K δ : ℝ}

/-- Normalized prediction from each last ring in the same underlying law. -/
def predict (μ : Measure Ω) (Y : I → MeasurableSpace Ω) (V : I → Ω → ℝ) (i : I) :=
  μ[V i | Y i]

/-- O i contains all data external to the i-th leg. Separation is
required only for the first two powers of the inner reading against
bounded exterior tests. -/
structure Ring (μ : Measure Ω) (Y O : I → MeasurableSpace Ω) (V : I → Ω → ℝ)
    (K δ : ℝ) : Prop where
  lower : 1 ≤ K
  nonneg : 0 ≤ δ
  inside : ∀ i, Y i ≤ mΩ
  outside : ∀ i, O i ≤ mΩ
  rings : ∀ i j, j ≠ i → Y j ≤ O i
  surface : ∀ i j, j ≠ i → Measurable[O i] (V j)
  measured : ∀ i, Measurable (V i)
  bound : ∀ i, ∀ᵐ x ∂μ, |V i x| ≤ K
  separate : ∀ i, ∀ d : ℕ, d = 1 ∨ d = 2 → ∀ B ≥ (0:ℝ), ∀ W : Ω → ℝ,
    Measurable[O i] W → (∀ᵐ x ∂μ, |W x| ≤ B) →
    |(∫ x, μ[(V i) ^ d | Y i] x * W x ∂μ) - ∫ x, V i x ^ d * W x ∂μ| ≤ δ * B

theorem Ring.predicted (h : Ring μ Y O V K δ) (i : I) :
    ∀ᵐ x ∂μ, |predict μ Y V i x| ≤ K :=
  ae_bdd_abs_condExp_of_ae_bdd_abs (h.bound i)

variable [DecidableEq I] {S A : Finset I} {i : I}

theorem Ring.external (h : Ring μ Y O V K δ) (S A : Finset I) (i : I) :
    Measurable[O i] (rest S A i (predict μ Y V) V) := by
  apply Finset.measurable_prod (f := mix A (predict μ Y V) V)
  intro j hj
  have hn := (mem_erase.mp hj).1
  by_cases hm : j ∈ A
  · rw [mix, ite_eq_left hm]
    have hy : Measurable[Y j] (predict μ Y V j) := stronglyMeasurable_condExp.measurable
    exact hy.mono (h.rings i j hn) le_rfl
  rw [mix, ite_eq_right hm]
  exact h.surface i j hn

theorem Ring.rest_bound (h : Ring μ Y O V K δ) (S A : Finset I) (i : I) :
    ∀ᵐ x ∂μ, |rest S A i (predict μ Y V) V x| ≤ K ^ S.card := by
  have he : ∀ᵐ x ∂μ, ∀ j ∈ S.erase i, |mix A (predict μ Y V) V j x| ≤ K := by
    apply (eventually_all_finset _).mpr
    intro j _
    by_cases hj : j ∈ A
    · rw [mix, ite_eq_left hj]
      exact h.predicted j
    rw [mix, ite_eq_right hj]
    exact h.bound j
  filter_upwards [he] with x hx
  rw [rest, word, Finset.abs_prod]
  exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) hx).trans (by
    rw [prod_const]
    exact pow_le_pow_right₀ h.lower (card_le_card (erase_subset _ _)))

/-- Recover first moments by replacing each forecast once. -/
theorem Ring.first (h : Ring μ Y O V K δ) (S : Finset I) :
    |(∫ x, word S (predict μ Y V) x ∂μ) - ∫ x, word S V x ∂μ| ≤
      S.card * (δ * K ^ S.card) := by
  apply compare_word
  intro A _ i _ _
  simpa only [pow_one, predict] using h.separate i 1 (.inl rfl) _
    (pow_nonneg (zero_le_one.trans h.lower) _)
    _ (h.external S A i) (h.rest_bound S A i)

/-- Conditional Jensen turns the first-power forecasts into second-power
tests on the same rings. All remaining factors are measurable outside. -/
theorem Ring.second [IsFiniteMeasure μ] (h : Ring μ Y O V K δ) (S : Finset I) :
    (∫ x, word S (predict μ Y V) x ^ 2 ∂μ) ≤ (∫ x, word S V x ^ 2 ∂μ) +
      S.card * (δ * (K ^ S.card) ^ 2) := by
  apply compare_square
  intro A _ i _ _
  let W := rest S A i (predict μ Y V) V
  have hw : Measurable[O i] (fun x => W x ^ 2) := (h.external S A i).pow_const _
  have hb : ∀ᵐ x ∂μ, |W x ^ 2| ≤ (K ^ S.card) ^ 2 := by
    filter_upwards [h.rest_bound S A i] with x hx
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hd := h.separate i 2 (.inr rfl) _ (sq_nonneg _) _ hw hb
  apply le_trans _ (sub_le_iff_le_add'.mp (le_trans (le_abs_self _) hd))
  have hv : MemLp (V i) 2 μ :=
    MemLp.of_bound (h.measured i).aestronglyMeasurable K (h.bound i)
  have hi : Integrable (fun x => μ[V i ^ 2 | Y i] x * W x ^ 2) μ :=
    integrable_condExp.mul_bdd (hw.mono (h.outside i) le_rfl).aestronglyMeasurable hb
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => mul_nonneg
    (sq_nonneg _) (sq_nonneg _)) hi ?_
  filter_upwards [square (h.inside i) hv] with x hx
  exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker
