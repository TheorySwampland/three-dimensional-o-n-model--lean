module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Finite.Variation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Tilted exterior resampling from an accurate inner record and a
uniform estimate on tests outside the inner cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside

open Finset MeasureTheory UniqueCFT.Entropy
open Equator.Loop.Time.Light.Wave
open Equator.Prior.Square (shannon)
open Recovery.Plane.Hole
open scoped Real

variable {α Ω : Type} [DecidableEq α] {Z S W X U Y : Finset α}
    [MeasurableSpace Ω] {ρ : Measure Ω} [IsFiniteMeasure ρ]
    {g : Ω → α → Bool} {A a F : Ω → ℝ}

omit [IsFiniteMeasure ρ] in
private theorem tilt_error (hA : Integrable A ρ) (ha : Integrable a ρ)
    (hf : Measurable F) (hb : ∀ ω, |F ω| ≤ 1) :
    |(∫ ω, A ω * F ω ∂ρ) - ∫ ω, a ω * F ω ∂ρ| ≤ ∫ ω, |A ω-a ω| ∂ρ := by
  have hf' : ∀ᵐ ω ∂ρ, ‖F ω‖ ≤ 1 := .of_forall fun ω => (Real.norm_eq_abs _).trans_le (hb ω)
  rw [← integral_sub (hA.mul_bdd hf.aestronglyMeasurable hf')
    (ha.mul_bdd hf.aestronglyMeasurable hf')]
  simp only [← sub_mul]
  refine (abs_integral_le_integral_abs ..).trans ?_
  refine integral_mono ((hA.sub ha).mul_bdd hf.aestronglyMeasurable hf').abs
    (hA.sub ha).abs fun ω => ?_
  change |(A ω - a ω) * F ω| ≤ |A ω - a ω|
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hb ω)

omit [DecidableEq α] in
private theorem measured_pair (hg : Measurable g) (F : Pattern W → Pattern X → ℝ) :
    Measurable (fun ω => F (readPattern W (g ω)) (readPattern X (g ω))) :=
  (measurable_of_countable (Function.uncurry F)).comp
    ((word_measurable hg W).prodMk (word_measurable hg X))

/-- Change the source weight only at the fine conditioning step.
Its size need not be uniform across lattice spacings. -/
theorem tilted_fine (μ : ProbabilityMeasure (α → Bool))
    (hg : MeasurePreserving g ρ μ.toMeasure) (hd : Disjoint W X)
    (hy : Y ∪ S = W) (hs : S ⊆ W) {ε B δ : ℝ}
    (hε : cmi (shannon μ) Y S X ≤ ε) (hA : Integrable A ρ)
    {a : Pattern W → ℝ} (hB : 0 ≤ B) (ha : ∀ w, |a w| ≤ B)
    (he : (∫ ω, |A ω - a (readPattern W (g ω))| ∂ρ) ≤ δ)
    {F : Pattern W → Pattern X → ℝ} (hF : ∀ w x, |F w x| ≤ 1) :
    |(∫ ω, A ω * F (readPattern W (g ω)) (readPattern X (g ω)) ∂ρ) -
     (∫ ω, A ω * forecast μ hs F (readPattern W (g ω)) ∂ρ)| ≤ 2*δ + 2*√ε*B := by
  have hm : Measurable (fun ω => a (readPattern W (g ω))) :=
    (measurable_of_countable a).comp (word_measurable hg.measurable W)
  have hi := Integrable.of_bound (μ := ρ) hm.aestronglyMeasurable B
    (.of_forall fun _ => (Real.norm_eq_abs _).trans_le (ha _))
  have h₁ := (tilt_error hA hi (measured_pair hg.measurable F) (fun _ => hF _ _)).trans he
  have h₂ := (tilt_error hA hi
    ((measurable_of_countable (forecast μ hs F)).comp (word_measurable hg.measurable W))
    (fun _ => forecast_bound μ hs hF _)).trans he
  have hf (w x) : |a w * F w x| ≤ B := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hF w x)).trans (ha w)
  have h₃ := resample_integral μ hg hd hy hs hε hB hf
  have hmul (ω : Ω) : (∑ x, Entropy.conditional μ (readPattern S (g ω)) x *
      (a (readPattern W (g ω)) * F (readPattern W (g ω)) x)) =
      a (readPattern W (g ω)) * forecast μ hs F (readPattern W (g ω)) := by
    unfold forecast
    rw [mul_sum]
    refine sum_congr rfl fun x _ => mul_left_comm _ _ _
  simp only [hmul] at h₃
  exact (show ∀ a b c d e t : ℝ, |a-c| ≤ e → |b-d| ≤ e → |c-d| ≤ t →
    |a-b| ≤ 2*e+t from fun _ _ _ _ _ _ h₁ h₂ h₃ => by
      rw [abs_le] at *
      constructor <;> linarith only [h₁,h₂,h₃]) _ _ _ _ _ _ h₁ h₂ h₃

/-- Transfer a uniform test bound outside the inner cube to the
error from deleting the off-plane part of the record. -/
theorem tilted_gap (μ : ProbabilityMeasure (α → Bool))
    (hg : MeasurePreserving g ρ μ.toMeasure) (hd : Disjoint W X)
    (hu : U ∪ Z = W) (hy : Y ∪ S = W) (hz : Z ⊆ S) (hs : S ⊆ W)
    {γ ε C δ : ℝ} (hγ : cmi (shannon μ) U Z X ≤ γ) (hε : cmi (shannon μ) Y S X ≤ ε)
    (hA : Integrable A ρ) (hA₀ : ∀ ω, 0 ≤ A ω) (hC : 0 ≤ C)
    (ht : ∀ f : Pattern S → ℝ, (∀ s, 0 ≤ f s ∧ f s ≤ 2) →
      (∫ ω, A ω * f (readPattern S (g ω)) ∂ρ) ≤
        C * (∫ ω, f (readPattern S (g ω)) ∂ρ) + 2*δ)
    {F : Pattern W → Pattern X → ℝ} (hF : ∀ w x, |F w x| ≤ 1) :
    |(∫ ω, A ω * forecast μ hs F (readPattern W (g ω)) ∂ρ) -
     (∫ ω, A ω * forecast μ (hz.trans hs) F (readPattern W (g ω)) ∂ρ)| ≤
       C * (2*√γ + 2*√ε) + 2*δ := by
  have hg' := hg.measurable
  have h₁ := word_mul hA hg' (forecast_bound μ hs hF)
  have h₂ := word_mul hA hg' (forecast_bound μ (hz.trans hs) hF)
  have hv (s) : |variation μ hz X s| ≤ 2 :=
    (abs_of_nonneg (variation_bound μ hz X s).1).trans_le (variation_bound μ hz X s).2
  rw [← integral_sub h₁ h₂]
  refine (abs_integral_le_integral_abs ..).trans ?_
  refine le_trans ?_ ((ht _ (variation_bound μ hz X)).trans
    (add_le_add (mul_le_mul_of_nonneg_left
      (variation_integral μ hg hd hu hy hz hs hγ hε) hC) le_rfl))
  refine integral_mono (h₁.sub h₂).abs (word_mul hA hg' hv) fun ω => ?_
  change |A ω * forecast μ hs F (readPattern W (g ω)) -
    A ω * forecast μ (hz.trans hs) F (readPattern W (g ω))| ≤
      A ω * variation μ hz X (readPattern S (g ω))
  rw [← mul_sub,abs_mul,abs_of_nonneg (hA₀ ω)]
  exact mul_le_mul_of_nonneg_left (forecast_diff μ hz hs hF _) (hA₀ ω)

/-- After paying the nonuniform price at the finer cut the final
error uses only a uniform exterior bound. -/
theorem tilted_resample (μ : ProbabilityMeasure (α → Bool))
    (hg : MeasurePreserving g ρ μ.toMeasure) (hd : Disjoint W X)
    (hu : U ∪ Z = W) (hy : Y ∪ S = W) (hz : Z ⊆ S) (hs : S ⊆ W)
    {γ ε C δ B : ℝ} (hγ : cmi (shannon μ) U Z X ≤ γ) (hε : cmi (shannon μ) Y S X ≤ ε)
    (hA : Integrable A ρ) (hA₀ : ∀ ω, 0 ≤ A ω) (hC : 0 ≤ C)
    (ht : ∀ f : Pattern S → ℝ, (∀ s, 0 ≤ f s ∧ f s ≤ 2) →
      (∫ ω, A ω * f (readPattern S (g ω)) ∂ρ) ≤
        C * (∫ ω, f (readPattern S (g ω)) ∂ρ) + 2*δ)
    {a : Pattern W → ℝ} (hB : 0 ≤ B) (ha : ∀ w, |a w| ≤ B)
    (he : (∫ ω, |A ω - a (readPattern W (g ω))| ∂ρ) ≤ δ)
    (h₁ : 2*√γ ≤ δ) (h₂ : 2*√ε ≤ δ) (h₃ : 2*√ε*B ≤ δ)
    {F : Pattern W → Pattern X → ℝ} (hF : ∀ w x, |F w x| ≤ 1) :
    |(∫ ω, A ω * F (readPattern W (g ω)) (readPattern X (g ω)) ∂ρ) -
     (∫ ω, A ω * forecast μ (hz.trans hs) F (readPattern W (g ω)) ∂ρ)| ≤
       (5 + 2*C)*δ := by
  have hi := tilted_fine μ hg hd hy hs hε hA hB ha he hF
  have hj := tilted_gap μ hg hd hu hy hz hs hγ hε hA hA₀ hC ht hF
  refine (abs_sub_le _ _ _).trans ((add_le_add hi hj).trans ?_)
  linarith only [h₃,mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hC]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside
end
