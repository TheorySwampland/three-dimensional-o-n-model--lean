module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks.Linear
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! Mixtures of readings over transverse coordinates. The squared radius left at a
site after its transverse part is the difference of the total one and the square of
that part. Such a mixture is a convolution in the squared radii and commutes with
all chain operators, traceaxis/active.md (4) for more than two components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Cut

open MeasureTheory Set
open scoped ENNReal
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain

variable {I V : Type} [Fintype I] [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
  {φ : (I → V) → ℝ≥0∞} {F H : Reading I} {q r : I → ℝ}

omit [Fintype I] [MeasurableSpace V] [BorelSpace V] in
/-- The transverse configurations allowed by the squared radii `r`. -/
def inside (r : I → ℝ) : Set (I → V) := {τ | ∀ i, ‖τ i‖ ^ 2 < r i}

omit [Fintype I] [MeasurableSpace V] [BorelSpace V] in
/-- The squared radii left in the plane. -/
def rest (r : I → ℝ) (τ : I → V) : I → ℝ := fun i => r i - ‖τ i‖ ^ 2

omit [Fintype I] [MeasurableSpace V] [BorelSpace V] in
theorem rest_pos {τ : I → V} (h : τ ∈ inside r) (i : I) : 0 < rest r τ i := sub_pos.mpr (h i)

omit [Fintype I] [MeasurableSpace V] [BorelSpace V] in
theorem rest_le (r : I → ℝ) (τ : I → V) : rest r τ ≤ r := fun _ => sub_le_self _ (sq_nonneg _)

omit [Fintype I] in
/-- The mixture of a reading with the weight `φ` of the transverse configuration. -/
def blend (μ : Measure (I → V)) (φ : (I → V) → ℝ≥0∞) (F : Reading I) : Reading I :=
  fun r => ∫⁻ τ, (inside r).indicator (fun τ => φ τ * F (rest r τ)) τ ∂μ

theorem measurable_joint (hφ : Measurable φ) (hF : Measurable F) :
    Measurable fun p : (I → ℝ) × (I → V) =>
      (inside p.1).indicator (fun τ => φ τ * F (rest p.1 τ)) p.2 := by
  have hn (i : I) : Measurable fun p : (I → ℝ) × (I → V) => ‖p.2 i‖ ^ 2 :=
    ((measurable_pi_apply i).comp measurable_snd).norm.pow_const 2
  have hr (i : I) : Measurable fun p : (I → ℝ) × (I → V) => p.1 i :=
    (measurable_pi_apply i).comp measurable_fst
  have hs : MeasurableSet {p : (I → ℝ) × (I → V) | ∀ i, ‖p.2 i‖ ^ 2 < p.1 i} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt (hn i) (hr i)
  have hm : Measurable fun p : (I → ℝ) × (I → V) => φ p.2 * F (rest p.1 p.2) :=
    (hφ.comp measurable_snd).mul (hF.comp (measurable_pi_iff.mpr fun i => (hr i).sub (hn i)))
  exact hm.indicator hs

theorem measurable_slice (hφ : Measurable φ) (hF : Measurable F) (r : I → ℝ) :
    Measurable ((inside r).indicator fun τ : I → V => φ τ * F (rest r τ)) :=
  (measurable_joint hφ hF).comp (measurable_const.prodMk measurable_id)

variable (μ : Measure (I → V))

theorem measurable_blend [SFinite μ] (hφ : Measurable φ) (hF : Measurable F) :
    Measurable (blend μ φ F) := (measurable_joint hφ hF).lintegral_prod_right'

omit [Fintype I] [BorelSpace V] in
theorem blend_mono (h : ∀ s, 0 ≤ s → s ≤ r → F s ≤ H s) : blend μ φ F r ≤ blend μ φ H r := by
  refine lintegral_mono fun τ => ?_
  by_cases ht : τ ∈ inside r
  · simp only [indicator_of_mem ht]
    exact mul_le_mul_right (h _ (fun i => (rest_pos ht i).le) (rest_le r τ)) _
  · simp only [indicator_of_notMem ht, le_refl]

omit [Fintype I] [BorelSpace V] in
theorem blend_congr (h : ∀ s, 0 ≤ s → s ≤ r → F s = H s) : blend μ φ F r = blend μ φ H r :=
  le_antisymm (blend_mono μ fun s hs hr => (h s hs hr).le)
    (blend_mono μ fun s hs hr => (h s hs hr).ge)

theorem blend_add (hφ : Measurable φ) (hF : Measurable F) (H : Reading I) (r : I → ℝ) :
    blend μ φ (fun s => F s + H s) r = blend μ φ F r + blend μ φ H r := by
  rw [blend, blend, blend, ← lintegral_add_left (measurable_slice hφ hF r)]
  refine lintegral_congr fun τ => ?_
  by_cases ht : τ ∈ inside r
  · simp only [indicator_of_mem ht, mul_add]
  · simp only [indicator_of_notMem ht, add_zero]

theorem blend_scale (hφ : Measurable φ) (hF : Measurable F) (c : ℝ≥0∞) (r : I → ℝ) :
    blend μ φ (fun s => c * F s) r = c * blend μ φ F r := by
  rw [blend, blend, ← lintegral_const_mul _ (measurable_slice hφ hF r)]
  refine lintegral_congr fun τ => ?_
  by_cases ht : τ ∈ inside r
  · simp only [indicator_of_mem ht, mul_left_comm]
  · simp only [indicator_of_notMem ht, mul_zero]

theorem blend_tsum {α : Type*} [Countable α] {f : α → Reading I} (hφ : Measurable φ)
    (hf : ∀ x, Measurable (f x)) (r : I → ℝ) :
    blend μ φ (fun s => ∑' x, f x s) r = ∑' x, blend μ φ (f x) r := by
  simp only [blend]
  rw [← lintegral_tsum fun x => (measurable_slice hφ (hf x) r).aemeasurable]
  refine lintegral_congr fun τ => ?_
  by_cases ht : τ ∈ inside r
  · simp only [indicator_of_mem ht, ENNReal.tsum_mul_left]
  · simp only [indicator_of_notMem ht, tsum_zero]

variable [DecidableEq I]

theorem primitive_blend [SFinite μ] (a : I) (hφ : Measurable φ) (hF : Measurable F) :
    primitive a (blend μ φ F) = blend μ φ (primitive a F) := by
  funext r
  have hm : Measurable fun p : ℝ × (I → V) => (inside (Function.update r a p.1)).indicator
      (fun τ => φ τ * F (rest (Function.update r a p.1) τ)) p.2 :=
    (measurable_joint hφ hF).comp (((measurable_change a r).comp measurable_fst).prodMk
      measurable_snd)
  refine (lintegral_lintegral_swap hm.aemeasurable).trans (lintegral_congr fun τ => ?_)
  have hc : 0 ≤ ‖τ a‖ ^ 2 := sq_nonneg _
  by_cases ht : τ ∈ inside r
  · have hu (t : ℝ) : τ ∈ inside (Function.update r a t) ↔ ‖τ a‖ ^ 2 < t := by
      refine ⟨fun h => by simpa using h a, fun h i => ?_⟩
      by_cases hi : i = a
      · subst i; simpa using h
      · rw [Function.update_of_ne hi]; exact ht i
    have hr (t : ℝ) : rest (Function.update r a t) τ =
        Function.update (rest r τ) a (t - ‖τ a‖ ^ 2) := by
      funext i
      by_cases hi : i = a
      · subst i; simp [rest]
      · simp [rest, Function.update_of_ne hi]
    rw [indicator_of_mem ht, primitive, ← lintegral_const_mul _
      (f := fun t => F (Function.update (rest r τ) a t))
      (hF.comp (measurable_change a (rest r τ))), ← lintegral_indicator measurableSet_Ioo,
      ← lintegral_indicator measurableSet_Ioo,
      ← lintegral_sub_right_eq_self (μ := volume) ((Ioo 0 (rest r τ a)).indicator
        fun s => φ τ * F (Function.update (rest r τ) a s)) (‖τ a‖ ^ 2)]
    refine lintegral_congr fun t => ?_
    by_cases h : ‖τ a‖ ^ 2 < t
    · by_cases hl : t < r a
      · rw [indicator_of_mem (show t ∈ Ioo 0 (r a) from ⟨hc.trans_lt h, hl⟩),
          indicator_of_mem (show τ ∈ _ from (hu t).mpr h),
          indicator_of_mem (show t - ‖τ a‖ ^ 2 ∈ Ioo 0 (rest r τ a) from
            ⟨sub_pos.mpr h, sub_lt_sub_right hl _⟩), hr]
      · rw [indicator_of_notMem (show t ∉ Ioo 0 (r a) from fun h' => hl h'.2),
          indicator_of_notMem (show t - ‖τ a‖ ^ 2 ∉ Ioo 0 (rest r τ a) from
            fun h' => hl ((sub_lt_sub_iff_right (‖τ a‖ ^ 2)).mp h'.2))]
    · rw [indicator_of_notMem (show t - ‖τ a‖ ^ 2 ∉ Ioo 0 (rest r τ a) from
        fun h' => h (sub_pos.mp h'.1))]
      by_cases hl : t ∈ Ioo 0 (r a)
      · rw [indicator_of_mem hl, indicator_of_notMem (show τ ∉ _ from fun h' => h ((hu t).mp h'))]
      · rw [indicator_of_notMem hl]
  · rw [indicator_of_notMem ht]
    refine (setLIntegral_congr_fun measurableSet_Ioo fun t hl => ?_).trans lintegral_zero
    refine indicator_of_notMem (fun h => ht fun i => ?_) _
    have hi := h i
    by_cases he : i = a
    · subst i
      rw [Function.update_self] at hi
      exact hi.trans hl.2
    · rwa [Function.update_of_ne he] at hi

theorem integrate_blend [SFinite μ] (w : List I) (hφ : Measurable φ) (hF : Measurable F) :
    integrate w (blend μ φ F) = blend μ φ (integrate w F) := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [integrate, ih, primitive_blend μ a hφ (measurable_integrate w hF)]; rfl

/-- A mixture over transverse coordinates commutes with every chain. -/
theorem act_blend [SFinite μ] (b : Kernel I) (hφ : Measurable φ) (hF : Measurable F) :
    act b (blend μ φ F) = blend μ φ (act b F) := by
  funext r
  unfold act
  rw [blend_tsum μ hφ fun w => (measurable_integrate w hF).const_mul (b w)]
  refine tsum_congr fun w => ?_
  rw [blend_scale μ hφ (measurable_integrate w hF), integrate_blend μ w hφ hF]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Cut
end
