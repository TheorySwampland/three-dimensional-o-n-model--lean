module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Moments of bounded functions in a probability space, lemma 2 and the product bound of section 二
of research/phase-diagram/work/deficit-merge.md. All exponents are natural numbers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant

open MeasureTheory Finset

variable {Ω : Type} [MeasurableSpace Ω]

/-- Bounded and measurable. -/
def Tame (F : Ω → ℝ) : Prop := Measurable F ∧ ∃ A, ∀ ω, |F ω| ≤ A

/-- The function cut off at `T`. -/
def clip (T : ℝ) (F : Ω → ℝ) (ω : Ω) : ℝ := max (-T) (min (F ω) T)

/-- The function minus its mean. -/
def centre (μ : Measure Ω) (F : Ω → ℝ) (ω : Ω) : ℝ := F ω - ∫ ω, F ω ∂μ

/-- The moments up to the order `D` are those of a function of the size `H`. -/
def Size (μ : Measure Ω) (D : ℕ) (H : ℝ) (F : Ω → ℝ) : Prop :=
  ∀ p : ℕ, 1 ≤ p → p ≤ D → ∫ ω, |F ω| ^ p ∂μ ≤ H ^ p

/-- The moments grow like those of an exponential variable. -/
def Mom (μ : Measure Ω) (H : ℝ) (F : Ω → ℝ) : Prop :=
  ∀ p : ℕ, 2 ≤ p → ∫ ω, |F ω| ^ p ∂μ ≤ (p * H) ^ p

namespace Tame

variable {F G : Ω → ℝ}

theorem const (c : ℝ) : Tame fun _ : Ω => c := ⟨measurable_const, |c|, fun _ => le_rfl⟩

theorem mul (hF : Tame F) (hG : Tame G) : Tame fun ω => F ω * G ω := by
  obtain ⟨A, hA⟩ := hF.2
  obtain ⟨B, hB⟩ := hG.2
  exact ⟨hF.1.mul hG.1, A * B, fun ω => by
    rw [abs_mul]; exact mul_le_mul (hA ω) (hB ω) (abs_nonneg _) ((abs_nonneg _).trans (hA ω))⟩

theorem add (hF : Tame F) (hG : Tame G) : Tame fun ω => F ω + G ω := by
  obtain ⟨A, hA⟩ := hF.2
  obtain ⟨B, hB⟩ := hG.2
  exact ⟨hF.1.add hG.1, A + B, fun ω => (abs_add_le _ _).trans (add_le_add (hA ω) (hB ω))⟩

theorem neg (hF : Tame F) : Tame fun ω => -F ω := by
  obtain ⟨A, hA⟩ := hF.2
  exact ⟨hF.1.neg, A, fun ω => by rw [abs_neg]; exact hA ω⟩

theorem sub (hF : Tame F) (hG : Tame G) : Tame fun ω => F ω - G ω := by
  simpa only [sub_eq_add_neg] using hF.add hG.neg

theorem abs (hF : Tame F) : Tame fun ω => |F ω| := by
  obtain ⟨A, hA⟩ := hF.2
  exact ⟨hF.1.norm, A, fun ω => by rw [abs_abs]; exact hA ω⟩

theorem prod {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} (h : ∀ i ∈ s, Tame (f i)) :
    Tame fun ω => ∏ i ∈ s, f i ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Tame.const (Ω := Ω) 1
  | insert a s ha ih =>
    simp only [prod_insert ha]
    exact (h a (mem_insert_self a s)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

theorem sum {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} (h : ∀ i ∈ s, Tame (f i)) :
    Tame fun ω => ∑ i ∈ s, f i ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Tame.const (Ω := Ω) 0
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem pow (hF : Tame F) (p : ℕ) : Tame fun ω => F ω ^ p := by
  simpa using Tame.prod (range p) (f := fun _ => F) fun _ _ => hF

theorem clip (hF : Tame F) (T : ℝ) : Tame (clip T F) := by
  refine ⟨measurable_const.max (hF.1.min measurable_const), |T|, fun ω => ?_⟩
  rw [Cumulant.clip, abs_le]
  have h1 := neg_abs_le T
  have h2 := le_abs_self T
  exact ⟨(neg_le_neg h2).trans (le_max_left _ _),
    max_le (by linarith) ((min_le_right _ _).trans h2)⟩

theorem centre (hF : Tame F) (μ : Measure Ω) : Tame (centre μ F) := hF.sub (.const _)

theorem integrable {μ : Measure Ω} [IsFiniteMeasure μ] (hF : Tame F) : Integrable F μ := by
  obtain ⟨A, hA⟩ := hF.2
  exact .of_bound hF.1.aestronglyMeasurable A (.of_forall hA)

end Tame

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Ω → ℝ} {D : ℕ} {H : ℝ}

omit [IsProbabilityMeasure μ] in
theorem Size.mono (h : Size μ D H F) {D' : ℕ} {H' : ℝ} (hD : D' ≤ D) (hH : H ≤ H') (h0 : 0 ≤ H) :
    Size μ D' H' F := fun p h1 hp => (h p h1 (hp.trans hD)).trans (pow_le_pow_left₀ h0 hH p)

omit [IsProbabilityMeasure μ] in
theorem Mom.mono (h : Mom μ H F) {H' : ℝ} (hH : H ≤ H') (h0 : 0 ≤ H) : Mom μ H' F :=
  fun p hp => (h p hp).trans (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left hH p.cast_nonneg) p)

theorem mean_pow_le (hF : Tame F) (p : ℕ) : |∫ ω, F ω ∂μ| ^ p ≤ ∫ ω, |F ω| ^ p ∂μ := by
  refine (pow_le_pow_left₀ (abs_nonneg _) abs_integral_le_integral_abs p).trans ?_
  exact (convexOn_pow p).map_integral_le (continuousOn_pow p) isClosed_Ici
    (.of_forall fun ω => abs_nonneg (F ω)) hF.abs.integrable (hF.abs.pow p).integrable

theorem moment_mono {G : Ω → ℝ} (hF : Tame F) (hG : Tame G) (h : ∀ ω, |F ω| ≤ |G ω|) (p : ℕ) :
    ∫ ω, |F ω| ^ p ∂μ ≤ ∫ ω, |G ω| ^ p ∂μ :=
  integral_mono (hF.abs.pow p).integrable (hG.abs.pow p).integrable
    fun ω => pow_le_pow_left₀ (abs_nonneg _) (h ω) p

theorem centre_pow_le (hF : Tame F) {p : ℕ} (hp : 1 ≤ p) :
    ∫ ω, |centre μ F ω| ^ p ∂μ ≤ 2 ^ p * ∫ ω, |F ω| ^ p ∂μ := by
  have h1 (ω : Ω) : |centre μ F ω| ^ p ≤ 2^(p-1) * (|F ω| ^ p + |∫ ω, F ω ∂μ| ^ p) := by
    refine (pow_le_pow_left₀ (abs_nonneg _) (abs_sub _ _) p).trans ?_
    exact add_pow_le (abs_nonneg _) (abs_nonneg _) p
  refine (integral_mono ((hF.centre μ).abs.pow p).integrable
    ((Tame.const (2^(p-1))).mul ((hF.abs.pow p).add (.const _))).integrable h1).trans ?_
  rw [integral_const_mul, integral_add (hF.abs.pow p).integrable (integrable_const _),
    integral_const, probReal_univ, one_smul]
  have h2 := mean_pow_le (μ := μ) hF p
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
  rw [Nat.add_sub_cancel, pow_succ (2:ℝ) q, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem Size.centre (h : Size μ D H F) (hF : Tame F) : Size μ D (2 * H) (centre μ F) :=
  fun p h1 hp => (centre_pow_le hF h1).trans <| by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left (h p h1 hp) (by positivity)

theorem Mom.centre (h : Mom μ H F) (hF : Tame F) : Mom μ (2 * H) (centre μ F) :=
  fun p hp => (centre_pow_le hF (by omega)).trans <| by
    rw [show (p * (2 * H)) ^ p = 2 ^ p * (p * H) ^ p by rw [← mul_pow]; ring]
    exact mul_le_mul_of_nonneg_left (h p hp) (by positivity)

omit [MeasurableSpace Ω] in
theorem abs_clip_le {T : ℝ} (hT : 0 ≤ T) (F : Ω → ℝ) (ω : Ω) : |clip T F ω| ≤ |F ω| := by
  have h1 := neg_abs_le (F ω)
  have h2 := le_abs_self (F ω)
  have h3 := abs_nonneg (F ω)
  rw [clip, abs_le]
  exact ⟨le_max_of_le_right (le_min h1 (by linarith)), max_le (by linarith) ((min_le_left _ _).trans h2)⟩

omit [MeasurableSpace Ω] in
theorem abs_clip_le_cut {T : ℝ} (hT : 0 ≤ T) (F : Ω → ℝ) (ω : Ω) : |clip T F ω| ≤ T :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem Mom.clip (h : Mom μ H F) (hF : Tame F) {T : ℝ} (hT : 0 ≤ T) : Mom μ H (clip T F) :=
  fun p hp => (moment_mono (hF.clip T) hF (abs_clip_le hT F) p).trans (h p hp)

theorem Mom.first (h : Mom μ H F) (hF : Tame F) (hH : 0 ≤ H) : ∫ ω, |F ω| ∂μ ≤ 2 * H := by
  have h1 := mean_pow_le (μ := μ) hF.abs 2
  simp only [abs_abs] at h1
  have h2 := h1.trans (h 2 le_rfl)
  rw [abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at h2
  exact le_of_sq_le_sq (by exact_mod_cast h2) (by positivity)

theorem Mom.size (h : Mom μ H F) (hF : Tame F) (hH : 0 ≤ H) (hD : 2 ≤ D) :
    Size μ D (D * H) F := by
  intro p h1 hp
  rcases h1.eq_or_lt with rfl | h2
  · simp only [pow_one]
    exact (h.first hF hH).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hD) hH)
  · refine (h p h2).trans (pow_le_pow_left₀ (by positivity) ?_ p)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp) hH

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant
end
