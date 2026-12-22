module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Weight
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Mass before a selected segment in `growth/stop.md`. The finite terminal
set is never resampled. A different partition only changes the order of
summation, including in the initial gap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height

open Budget MeasureTheory
open scoped ENNReal

variable {I Ω : Type*} [MeasurableSpace Ω]

/-- Unnormalized sum over true endpoints and words. Time variables may
already have been integrated in the ordinary bridge weights `B`. -/
def total (μ : Measure Ω) (T : Finset I) (B : I → List I → ℝ≥0∞)
    (W : I → List I → Ω → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ b ∈ T, ∑' w, (∫⁻ ω, W b w ω ∂μ) * B b w

/-- The incoming mass of segment number `i`, or the final mass when
`i = L.length`. The empty product at `i = 0` is also used when `L = []`. -/
def mass (μ : Measure Ω) (T : Finset I) (B : I → List I → ℝ≥0∞)
    (a : ℝ) (L : List Segment) (E : Event I Ω) (i : ℕ) : ℝ≥0∞ :=
  total μ T B (weight a (L.take i) E)

variable {μ : Measure Ω} {T : Finset I} {B : I → List I → ℝ≥0∞}
  {W V : I → List I → Ω → ℝ≥0∞} {a : ℝ} {L : List Segment} {E : Event I Ω} {i : ℕ}

theorem total_mono (h : ∀ b ∈ T, ∀ w, B b w ≠ 0 → ∀ ω, W b w ω ≤ V b w ω) :
    total μ T B W ≤ total μ T B V := by
  refine Finset.sum_le_sum fun b hb => tsum_le_tsum fun w => ?_
  by_cases hw : B b w = 0
  · simp [hw]
  exact mul_le_mul_left (lintegral_mono (h b hb w hw)) _

theorem total_const_mul {r : ℝ≥0∞} (hr : r ≠ ∞) :
    total μ T B (fun b w ω => r * W b w ω) = r * total μ T B W := by
  simp only [total, lintegral_const_mul' _ _ hr, mul_assoc, Finset.mul_sum,
    ENNReal.tsum_mul_left]

theorem total_add (hW : ∀ b ∈ T, ∀ w, Measurable (W b w)) :
    total μ T B (fun b w ω => W b w ω + V b w ω) = total μ T B W + total μ T B V := by
  unfold total
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [← tsum_add]
  refine tsum_congr fun w => ?_
  rw [lintegral_add_left (hW b hb w), add_mul]

/-- For first crossing one may fix the *whole* wave table, prove the
bound for that table, and only then average. -/
theorem total_eq_lintegral [Countable I] (hW : ∀ b ∈ T, ∀ w, Measurable (W b w)) :
    total μ T B W = ∫⁻ ω, ∑ b ∈ T, ∑' w, W b w ω * B b w ∂μ := by
  rw [lintegral_finsetSum T (f := fun b ω => ∑' w, W b w ω * B b w) (fun b hb =>
    Measurable.tsum fun w => (hW b hb w).mul_const _)]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [lintegral_tsum (f := fun w ω => W b w ω * B b w)
    (fun w => ((hW b hb w).mul_const _).aemeasurable)]
  exact tsum_congr fun w => (lintegral_mul_const _ (hW b hb w)).symm

/-- Any disjoint partition of the same terminal window can be used at
a gap. In particular there is no charge for an initial subdivision. -/
theorem mass_partition {D : Type*} [DecidableEq D] (f : I → D) (C : Finset D)
    (hf : ∀ b ∈ T, f b ∈ C) :
    ∑ d ∈ C, mass μ (T.filter fun b => f b = d) B a L E i = mass μ T B a L E i :=
  Finset.sum_fiberwise_of_maps_to hf _

@[simp] theorem mass_zero [IsProbabilityMeasure μ] :
    mass μ T B a L E 0 = ∑ b ∈ T, ∑' w, B b w := by
  simp [mass, total]

theorem mass_bounds (hi : i < L.length) (ha : 0 ≤ a) (hs : L[i].u ≤ L[i].v) :
    ENNReal.ofReal (reserve a L[i]) * mass μ T B a L E i ≤ mass μ T B a L E (i + 1) ∧
      mass μ T B a L E (i + 1) ≤ mass μ T B a L E i := by
  unfold mass
  rw [← total_const_mul ENNReal.ofReal_ne_top]
  exact ⟨total_mono fun _ _ _ _ _ => (weight_bounds hi ha hs).1,
    total_mono fun _ _ _ _ _ => (weight_bounds hi ha hs).2⟩

theorem mass_decreasing {x : ℕ → ℝ} {η : ℝ} {k₀ k J N : ℕ}
    (hL : Admissible x η k₀ k J N L) (ha : 0 ≤ a) :
    ∀ i < L.length, mass μ T B a L E (i + 1) ≤ mass μ T B a L E i := by
  intro i hi
  refine (mass_bounds hi ha ?_).2
  have hv := hL.valid L[i] (List.getElem_mem hi)
  unfold Segment.Valid at hv
  split at hv <;> omega

/-- The lower inequality of `growth/stop.md` (3), before taking ratios. -/
theorem reserve_mul_mass_le (hi : i < L.length) (ha : 0 ≤ a) (hs : L[i].u ≤ L[i].v) :
    ENNReal.ofReal ((2 : ℝ) ^ (-a * ((L[i].v : ℝ) - L[i].u))) * mass μ T B a L E i ≤
      mass μ T B a L E (i + 1) :=
  (mass_bounds hi ha hs).1

/-- Unnormalized mass of an additional event at the current segment.
This definition always uses the old weight, also on the enlarged event. -/
def eventMass (μ : Measure Ω) (T : Finset I) (B : I → List I → ℝ≥0∞)
    (a : ℝ) (L : List Segment) (E : Event I Ω) (i : ℕ)
    (D : I → List I → Set Ω) : ℝ≥0∞ :=
  total μ T B fun b w => (D b w).indicator (weight a (L.take i) E b w)

/-- The unnormalized form of `growth/long.md` (2). Event inclusion need
only be proved on genuine bridges to the original terminal window. -/
theorem mass_succ_le_of_subset {D : I → List I → Set Ω} {k : ℕ}
    (hi : i < L.length) (hk : L[i].u + k = L[i].v)
    (hmeas : ∀ b ∈ T, ∀ w, Measurable (weight a (L.take i) E b w))
    (hD : ∀ b ∈ T, ∀ w, B b w ≠ 0 → E L[i] b w ⊆ D b w) :
    mass μ T B a L E (i + 1) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-a * k)) * mass μ T B a L E i +
      eventMass μ T B a L E i D := by
  unfold mass eventMass
  rw [← total_const_mul ENNReal.ofReal_ne_top,
    ← total_add (W := fun b w ω => ENNReal.ofReal ((2 : ℝ) ^ (-a * k)) *
      weight a (L.take i) E b w ω) (fun b hb w => measurable_const.mul (hmeas b hb w))]
  refine total_mono fun b hb w hw ω => ?_
  rw [weight_take_succ hi, reserve_of_length hk]
  by_cases he : ω ∈ E L[i] b w
  · rw [retain_of_mem he, one_mul, Set.indicator_of_mem (hD b hb w hw he)]
    exact le_add_self
  · rw [retain_of_notMem he]
    exact le_self_add

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height
end
