module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Trial.Word

/-! The endpoint change and the count of admissible old children in
`returnmark/step.md`. The comparison on a new bridge always tests the
*old* child's event. Averaging over a fresh wave is performed at fixed
lattice word, so no independence between the events of different children
is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Trial

open MeasureTheory Set
open scoped ENNReal

variable {D W Ξ : Type*} {T B : W → ℝ≥0∞} {σ : D → W → ℝ≥0∞} {r L : ℝ≥0∞}

/-- The actual endpoint is used to choose a child only on the old side. -/
def child (f : W → D) (d : D) (T : W → ℝ≥0∞) : W → ℝ≥0∞ :=
  {w | f w = d}.indicator T

theorem select_child (σ : D → W → ℝ≥0∞) (f : W → D) (T : W → ℝ≥0∞) :
    weighted (fun w => σ (f w) w) T = ∑' d, weighted (σ d) (child f d T) := by
  unfold weighted
  rw [tsum_comm]
  refine tsum_congr fun w => ?_
  rw [tsum_eq_single (f w)]
  · simp [child]
  · intro d hd
    simp [child, Ne.symm hd]

/-- `T` is the old marked mass, `B` the unmarked mass in the enlarged cell.
A count bound is only needed on words of nonzero new mass. -/
theorem count_after_transfer (f : W → D)
    (hmove : ∀ d, weighted (σ d) (child f d T) ≤ r * weighted (σ d) B)
    (hcount : ∀ w, B w ≠ 0 → ∑' d, σ d w ≤ L) :
    weighted (fun w => σ (f w) w) T ≤ r * L * ∑' w, B w := by
  rw [select_child]
  refine (tsum_le_tsum hmove).trans ?_
  rw [ENNReal.tsum_mul_left, mul_assoc]
  apply mul_le_mul_right
  unfold weighted
  rw [tsum_comm, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun w => ?_
  rw [ENNReal.tsum_mul_right]
  by_cases hz : B w = 0
  · simp [hz]
  exact mul_le_mul_left (hcount w hz) _

variable [MeasurableSpace Ξ] {ν : Measure Ξ} {A : W → Set Ξ} {E : D → W → Set Ξ}

/-- For a fixed wave sum the weights of the selected words. -/
def passed (A : W → Set Ξ) (T : W → ℝ≥0∞) (ξ : Ξ) : ℝ≥0∞ :=
  ∑' w, (A w).indicator (fun _ => T w) ξ

variable [Countable W]

theorem passed_measurable (hA : ∀ w, MeasurableSet (A w)) (T : W → ℝ≥0∞) :
    Measurable (passed A T) :=
  Measurable.tsum fun w => measurable_const.indicator (hA w)

theorem average_passed (ν : Measure Ξ) (hA : ∀ w, MeasurableSet (A w)) (T : W → ℝ≥0∞) :
    (∫⁻ ξ, passed A T ξ ∂ν) = weighted (fun w => ν (A w)) T := by
  unfold passed weighted
  rw [lintegral_tsum (fun w => (measurable_const.indicator (hA w)).aemeasurable)]
  exact tsum_congr fun w => (lintegral_indicator_const (hA w) _).trans (mul_comm _ _)

/-- Exchange ends conditionally on the wave and then sum over old children.
Here `r` includes the volume ratio and `L` bounds the expected number of
admissible old children on the same completed new bridge. -/
theorem transfer_then_count (f : W → D) (hE : ∀ d w, MeasurableSet (E d w))
    (hmove : ∀ d, ∀ᵐ ξ ∂ν, passed (E d) (child f d T) ξ ≤ r * passed (E d) B ξ)
    (hcount : ∀ w, B w ≠ 0 → ∑' d, ν (E d w) ≤ L) :
    weighted (fun w => ν (E (f w) w)) T ≤ r * L * ∑' w, B w := by
  refine count_after_transfer (σ := fun d w => ν (E d w)) f (fun d => ?_) hcount
  rw [← average_passed ν (hE d), ← average_passed ν (hE d),
    ← lintegral_const_mul r (passed_measurable (hE d) B)]
  exact lintegral_mono_ae (hmove d)

theorem WordEstimate.of_transfer [IsProbabilityMeasure ν] {P S : W → ℝ≥0∞} {c C : ℝ}
    (f : W → D) (hE : ∀ d w, MeasurableSet (E d w))
    (hmove : ∀ d, ∀ᵐ ξ ∂ν, passed (E d) (child f d T) ξ ≤ r * passed (E d) B ξ)
    (hcount : ∀ w, B w ≠ 0 → ∑' d, ν (E d w) ≤ L)
    (hsmall : r * L * (∑' w, B w) ≤ ENNReal.ofReal (c / 2) * ∑' w, P w)
    (hfinite : ∑' w, P w ≠ ∞)
    (hsquare : ∀ w, SquareBound c C (P w) (T w) (S w))
    (h₁ : ENNReal.ofReal c * (∑' w, P w) ≤ ∑' w, T w)
    (h₂ : (∑' w, S w) ≤ ENNReal.ofReal C * ∑' w, P w) :
    WordEstimate P T S (fun w => ν (E (f w) w)) c C :=
  ⟨hfinite, fun _ => prob_le_one, hsquare, h₁, h₂,
    (transfer_then_count f hE hmove hcount).trans hsmall⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Trial
end
