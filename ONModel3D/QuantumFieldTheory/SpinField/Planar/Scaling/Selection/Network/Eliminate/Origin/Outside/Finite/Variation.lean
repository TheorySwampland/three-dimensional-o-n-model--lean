module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Finite.Resample
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Distant
import Mathlib.Tactic.Linarith

/-! Relative cost of changing the record on which the remote sample depends. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside

open Finset MeasureTheory UniqueCFT.Entropy
open Equator.Loop.Time.Light.Wave
open Equator.Prior.Square (shannon)
open Recovery.Plane.Hole
open scoped Real

variable {α : Type} [DecidableEq α] {W X Z S : Finset α}
    {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω} [IsFiniteMeasure ρ]
    {g : Ω → α → Bool}

/-- The predicted bounded test after resampling the exterior. -/
def forecast (μ : ProbabilityMeasure (α → Bool)) (hz : Z ⊆ W)
    (F : Pattern W → Pattern X → ℝ) (w : Pattern W) : ℝ :=
  ∑ x, Entropy.conditional μ (restrictBits hz w) x * F w x

theorem forecast_bound (μ : ProbabilityMeasure (α → Bool)) (hz : Z ⊆ W)
    {F : Pattern W → Pattern X → ℝ} (hF : ∀ w x, |F w x| ≤ 1) (w : Pattern W) :
    |forecast μ hz F w| ≤ 1 := by
  unfold forecast
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (Distant.conditional_total μ (restrictBits hz w) X).le
  refine sum_le_sum fun x _ => ?_
  have hp := Entropy.conditional_nonneg μ (restrictBits hz w) x
  rw [abs_mul,abs_of_nonneg hp]
  exact mul_le_of_le_one_right hp (hF w x)

omit [DecidableEq α] in
theorem word_measurable (hg : Measurable g) (W : Finset α) :
    Measurable (fun ω => readPattern W (g ω)) :=
  (show Measurable (readPattern W) from Measurable.of_eval fun _ => measurable_pi_apply _).comp hg

omit [DecidableEq α] [IsFiniteMeasure ρ] in
theorem word_mul {A : Ω → ℝ} (hA : Integrable A ρ) (hg : Measurable g)
    {B : ℝ} {f : Pattern W → ℝ} (hf : ∀ w, |f w| ≤ B) :
    Integrable (fun ω => A ω * f (readPattern W (g ω))) ρ :=
  hA.mul_bdd ((measurable_of_countable f).comp (word_measurable hg W)).aestronglyMeasurable
    (.of_forall fun _ => (Real.norm_eq_abs _).trans_le (hf _))

/-- Total variation of the two exterior laws is itself a bounded
observable of the larger record. -/
def variation (μ : ProbabilityMeasure (α → Bool)) (hz : Z ⊆ S)
    (X : Finset α) (s : Pattern S) : ℝ :=
  ∑ x : Pattern X,
    |Entropy.conditional μ s x - Entropy.conditional μ (restrictBits hz s) x|

theorem variation_bound (μ : ProbabilityMeasure (α → Bool)) (hz : Z ⊆ S)
    (X : Finset α) (s : Pattern S) : 0 ≤ variation μ hz X s ∧ variation μ hz X s ≤ 2 := by
  refine ⟨sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  calc
    _ ≤ ∑ x : Pattern X, (Entropy.conditional μ s x +
        Entropy.conditional μ (restrictBits hz s) x) := by
      refine sum_le_sum fun x _ => ?_
      simpa only [abs_of_nonneg (Entropy.conditional_nonneg μ _ _)] using
        abs_sub (Entropy.conditional μ s x) (Entropy.conditional μ (restrictBits hz s) x)
    _ = 2 := by rw [sum_add_distrib,Distant.conditional_total,Distant.conditional_total,one_add_one_eq_two]

theorem forecast_diff (μ : ProbabilityMeasure (α → Bool)) (hz : Z ⊆ S) (hs : S ⊆ W)
    {F : Pattern W → Pattern X → ℝ} (hF : ∀ w x, |F w x| ≤ 1) (w : Pattern W) :
    |forecast μ hs F w - forecast μ (hz.trans hs) F w| ≤ variation μ hz X (restrictBits hs w) := by
  unfold forecast
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [← sub_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hF w x)

private theorem forecast_integrable (μ : ProbabilityMeasure (α → Bool)) (hg : Measurable g)
    (hs : S ⊆ W) {F : Pattern W → Pattern X → ℝ} (hF : ∀ w x, |F w x| ≤ 1) :
    Integrable (fun ω => forecast μ hs F (readPattern W (g ω))) ρ :=
  Integrable.of_bound ((measurable_of_countable (forecast μ hs F)).comp
    (word_measurable hg W)).aestronglyMeasurable 1
    (.of_forall fun _ => (Real.norm_eq_abs _).trans_le (forecast_bound μ hs hF _))

/-- A common unit test detects the whole difference of the two
forecast laws, without a factor counting the outcomes. -/
theorem variation_integral (μ : ProbabilityMeasure (α → Bool))
    (hg : MeasurePreserving g ρ μ.toMeasure) (hd : Disjoint W X)
    {U Y : Finset α} (hu : U ∪ Z = W) (hy : Y ∪ S = W)
    (hz : Z ⊆ S) (hs : S ⊆ W) {δ ε : ℝ}
    (hδ : cmi (shannon μ) U Z X ≤ δ) (hε : cmi (shannon μ) Y S X ≤ ε) :
    (∫ ω, variation μ hz X (readPattern S (g ω)) ∂ρ) ≤ 2 * √δ + 2 * √ε := by
  let F (w : Pattern W) (x : Pattern X) : ℝ :=
    if Entropy.conditional μ (restrictBits (hz.trans hs) w) x ≤
       Entropy.conditional μ (restrictBits hs w) x then 1 else -1
  have hF (w x) : |F w x| ≤ 1 := by unfold F; split <;> simp
  have hf (w : Pattern W) :
      variation μ hz X (restrictBits hs w) = forecast μ hs F w - forecast μ (hz.trans hs) F w := by
    unfold variation forecast
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    let a := Entropy.conditional μ (restrictBits hs w) x
    let b := Entropy.conditional μ (restrictBits (hz.trans hs) w) x
    change |a-b| = a * (if b ≤ a then 1 else -1) - b * (if b ≤ a then 1 else -1)
    split
    · next h => rw [abs_of_nonneg (sub_nonneg.mpr h),mul_one,mul_one]
    · next h => rw [abs_of_neg (sub_neg.mpr (not_le.mp h))]; ring
  have e : (∫ ω, variation μ hz X (readPattern S (g ω)) ∂ρ) =
      (∫ ω, forecast μ hs F (readPattern W (g ω)) ∂ρ) -
      (∫ ω, forecast μ (hz.trans hs) F (readPattern W (g ω)) ∂ρ) := by
    rw [← integral_sub (forecast_integrable μ hg.measurable hs hF)
      (forecast_integrable μ hg.measurable (hz.trans hs) hF)]
    exact integral_congr_ae (.of_forall fun ω => hf (readPattern W (g ω)))
  rw [e]
  have h₁ := (abs_le.mp (resample_integral μ hg hd hu (hz.trans hs) hδ zero_le_one hF)).2
  have h₂ := (abs_le.mp (resample_integral μ hg hd hy hs hε zero_le_one hF)).1
  rw [mul_one] at h₁ h₂
  exact (show ∀ a b c d e : ℝ, a - c ≤ d → -e ≤ a - b → b - c ≤ d + e from
    fun _ _ _ _ _ h k => by linarith only [h,k]) _ _ _ _ _ h₁ h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside
end
