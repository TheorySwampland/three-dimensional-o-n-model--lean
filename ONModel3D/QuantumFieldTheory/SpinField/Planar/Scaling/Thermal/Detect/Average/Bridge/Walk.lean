module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Walk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Fact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Bridge.Precision
import Mathlib.Tactic.FieldSimp

/-! The finite averaging hypothesis in terms of the ordinary walk
alone, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Bridge

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Bridge

section

variable {β : ℝ}

noncomputable section

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian (boxSum)
open Ramp (Panel)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
variable {c : Site} {r m : ℕ} {Λ J S U V : Finset Site} {H N M D C ν P Q : ℝ}
    {μ : ProbabilityMeasure (SpinConfiguration 2)} {L R Y : Ramp.Panel}
    {Ω : Type} [MeasurableSpace Ω] {ρ : ProbabilityMeasure Ω}

variable (β) in
variable [Coupling β] in
def totalMiss (μ : ProbabilityMeasure (SpinConfiguration 2)) (U V S Λ : Finset Site) :=
  ∑ x ∈ U, ∑ y ∈ V, miss β μ S x y Λ

variable (β) in
variable [Coupling β] in
/-- The avoidance hypothesis at a single finite radius. -/
structure Mean (μ : ProbabilityMeasure (SpinConfiguration 2)) (ρ : ProbabilityMeasure Ω)
    (U V : Finset Site) (S : Ω → Finset Site) (Λ : Finset Site) (r : ℕ) (P : ℝ) : Prop where
  finite : Integrable (fun t => totalMiss β μ U V (S t) Λ) ρ.toMeasure
  bound : (∫ t, totalMiss β μ U V (S t) Λ ∂ρ.toMeasure) ≤ (125 * (r:ℝ)^3)^2 * P

variable [Coupling β] in
theorem Mean.of_pairs (hr : 1 ≤ r) (hp : 0 ≤ P)
    (hu : U ⊆ move c (box (2*r))) (hv : V ⊆ move c (box (2*r)))
    {S : Ω → Finset Site}
    (hi : ∀ x ∈ U, ∀ y ∈ V, Integrable (fun t => miss β μ (S t) x y Λ) ρ.toMeasure)
    (hb : ∀ x ∈ U, ∀ y ∈ V, (∫ t, miss β μ (S t) x y Λ ∂ρ.toMeasure) ≤ P) :
    Mean β μ ρ U V S Λ r P := by
  have h (x) (hx : x ∈ U) : Integrable
      (fun t => ∑ y ∈ V, miss β μ (S t) x y Λ) ρ.toMeasure :=
    integrable_finsetSum _ (hi x hx)
  refine ⟨integrable_finsetSum _ h,?_⟩
  unfold totalMiss
  rw [integral_finsetSum _ h]
  refine le_trans (b := ∑ _x ∈ U, ∑ _y ∈ V, P) ?_ ?_
  · refine sum_le_sum fun x hx => ?_
    rw [integral_finsetSum _ (hi x hx)]
    exact sum_le_sum (hb x hx)
  simp only [sum_const,nsmul_eq_mul]
  rw [← mul_assoc, sq (125 * _)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (site_count hr hu) (site_count hr hv) (by positivity) (by positivity)) hp

variable [Coupling β] in
theorem sampled_miss (C D M : ℝ) (m : ℕ) (hh : 1 ≤ H) (hp : 0 ≤ P)
    {S : Ω → Finset Site} (w : Mean β μ ρ U V S Λ r P) {f : Ω → ℝ}
    (hf : Integrable f ρ.toMeasure)
    (hb : ∀ t, f t ≤ control C D M m r H Q U V (fun x y => miss β μ (S t) x y Λ)) :
    (∫ t, f t ∂ρ.toMeasure) ≤ loss C D M m H P Q :=
  sampled_total C D M m r H Q (F := fun t x y => miss β μ (S t) x y Λ)
    (U := U) (V := V) hh hp w.finite w.bound hf hb

end

end

section

variable {β : ℝ}

noncomputable section

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian (twoPoint)

open NonGaussian.Bridge (freeGraph ordinary ordinary_total response_le_twoPoint)
open NonGaussian.Bridge.Prediction (observedSites misses through visits through_add)
open NonGaussian.Bridge.Trial (passed weighted passed_measurable average_passed)
open scoped ENNReal
variable {Λ U V : Finset Site} {r : ℕ} {c : Site} {P : ℝ}
    {μ : ProbabilityMeasure (SpinConfiguration 2)}
    {Ω : Type} [MeasurableSpace Ω] {ρ : ProbabilityMeasure Ω}
    {A : Ω → Finset Site}

namespace Walk
open Scaling.Equator.Window.Bridge.Walk

local notation "G" => NonGaussian.Bridge.freeGraph (le_of_lt (coupling_pos β)) Λ

variable [Coupling β] in
omit [MeasurableSpace Ω] in
theorem unpinned (A : Ω → Finset Site) (t : Ω) (x y : ↥Λ) :
    NonGaussian.Bridge.Prediction.misses G (NonGaussian.Bridge.Prediction.observedSites Λ (A t)) x y = NonGaussian.Bridge.Trial.passed (clear A) (NonGaussian.Bridge.ordinary G 1 x y) t := by
  rw [← ENNReal.add_right_inj
    (NonGaussian.Bridge.Prediction.finite G (NonGaussian.Bridge.Prediction.observedSites Λ (A t)) x y).1,
    NonGaussian.Bridge.Prediction.through_add,← NonGaussian.Bridge.ordinary_total G zero_le_one,NonGaussian.Bridge.Prediction.through,NonGaussian.Bridge.Trial.passed,← tsum_add]
  refine tsum_congr fun w => ?_
  have he : t ∈ clear A w ↔ ∀ i ∈ w, i ∉ NonGaussian.Bridge.Prediction.observedSites Λ (A t) := by simp [clear]
  by_cases h : t ∈ clear A w
  · rw [NonGaussian.Bridge.Prediction.visits,ite_eq_left (he.mp h),Set.indicator_of_mem h,zero_add]
  rw [NonGaussian.Bridge.Prediction.visits,ite_eq_right (mt he.mpr h),Set.indicator_of_notMem h,add_zero]

variable (β) in
variable [Coupling β] in
def averaged (ρ : ProbabilityMeasure Ω) (A : Ω → Finset Site) (x y : ↥Λ) :=
  NonGaussian.Bridge.Trial.weighted (fun w => ρ.toMeasure (clear A w)) (NonGaussian.Bridge.ordinary G 1 x y)

variable [Coupling β] in
theorem averaged_eq (h : ∀ x, MeasurableSet {t | x ∈ A t}) (x y : ↥Λ) :
    (∫⁻ t, NonGaussian.Bridge.Prediction.misses G (NonGaussian.Bridge.Prediction.observedSites Λ (A t)) x y ∂ρ.toMeasure) = averaged β ρ A x y := by
  simp_rw [unpinned]
  exact NonGaussian.Bridge.Trial.average_passed _ (measurable_clear h) _

variable [Coupling β] in
theorem measurable_misses (h : ∀ x, MeasurableSet {t | x ∈ A t}) (x y : ↥Λ) :
    Measurable (fun t => NonGaussian.Bridge.Prediction.misses G (NonGaussian.Bridge.Prediction.observedSites Λ (A t)) x y) := by
  simp_rw [unpinned]
  exact NonGaussian.Bridge.Trial.passed_measurable (measurable_clear h) _

variable [Coupling β] in
theorem normalized (μ : ProbabilityMeasure (SpinConfiguration 2))
    (h : ∀ x, MeasurableSet {t | x ∈ A t}) (x y : ↥Λ) :
    (∫ t, miss β μ (A t) x.val y.val Λ ∂ρ.toMeasure) =
      (averaged β ρ A x y).toReal / NonGaussian.twoPoint μ (y.val-x.val) := by
  have hp (t) := (NonGaussian.Bridge.Prediction.finite G (NonGaussian.Bridge.Prediction.observedSites Λ (A t)) x y).2
  simp_rw [miss_at μ _ x y,Channel.fraction]
  rw [integral_div,integral_toReal (measurable_misses h x y).aemeasurable
    (ae_of_all _ fun t => lt_top_iff_ne_top.mpr (hp t)),averaged_eq h]

variable [Coupling β] in
theorem miss_integrable (hμ : Row β μ)
    (h : ∀ x, MeasurableSet {t | x ∈ A t}) (x y : ↥Λ) (ρ : ProbabilityMeasure Ω) :
    Integrable (fun t => miss β μ (A t) x.val y.val Λ) ρ.toMeasure := by
  have hm : Measurable (fun t => miss β μ (A t) x.val y.val Λ) := by
    simp_rw [miss_at μ _ x y,Channel.fraction]
    exact (measurable_misses h x y).ennreal_toReal.div_const _
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun t => ?_)
  have he := miss_bounds hμ (A t) x.val y.val Λ
  rw [Real.norm_eq_abs,abs_of_nonneg he.1]
  exact he.2

variable [Coupling β] in
theorem expected_le (hμ : Row β μ)
    (h : ∀ x, MeasurableSet {t | x ∈ A t}) (x y : ↥Λ) (hp : 0 ≤ P)
    (hb : averaged β ρ A x y ≤ ENNReal.ofReal P * ENNReal.ofReal (NonGaussian.twoPoint μ (y.val-x.val))) :
    (∫ t, miss β μ (A t) x.val y.val Λ ∂ρ.toMeasure) ≤ P := by
  rw [normalized μ h]
  have he := (NonGaussian.Bridge.response_nonneg G 1 x y).trans
    (hμ.response_le_twoPoint le_rfl x y)
  rcases he.eq_or_lt with h₀ | h₀
  · rwa [← h₀,div_zero]
  rw [div_le_iff₀ h₀]
  have hm := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top) hb
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hp,ENNReal.toReal_ofReal he] at hm

variable [Coupling β] in
/-- Split before averaging. The exception is charged in the
ordinary path law, while the probability of missing any other
supported word is charged under the independent plan. -/
theorem split (hμ : Row β μ) (x y : ↥Λ)
    (B : Set (List ↥Λ)) {P₁ P₂ : ℝ} (h₁ : 0 ≤ P₁) (h₂ : 0 ≤ P₂)
    (hb : (∑' w, B.indicator (NonGaussian.Bridge.ordinary G 1 x y) w) ≤ ENNReal.ofReal P₁ *
      ENNReal.ofReal (NonGaussian.twoPoint μ (y.val-x.val)))
    (hg : ∀ w, NonGaussian.Bridge.ordinary G 1 x y w ≠ 0 → w ∉ B →
      ρ.toMeasure (clear A w) ≤ ENNReal.ofReal P₂) :
    averaged β ρ A x y ≤ ENNReal.ofReal (P₁ + P₂) * ENNReal.ofReal (NonGaussian.twoPoint μ (y.val-x.val)) := by
  rw [ENNReal.ofReal_add h₁ h₂,add_mul]
  have hh := ENNReal.ofReal_le_ofReal (hμ.response_le_twoPoint le_rfl x y)
  rw [← NonGaussian.Bridge.ordinary_total G zero_le_one] at hh
  refine le_trans ?_ (add_le_add hb (mul_le_mul_right hh _))
  rw [← ENNReal.tsum_mul_left,← tsum_add]
  unfold averaged NonGaussian.Bridge.Trial.weighted
  refine tsum_le_tsum fun w => ?_
  by_cases he : NonGaussian.Bridge.ordinary G 1 x y w = 0
  · rw [he,mul_zero]
    exact bot_le
  by_cases hw : w ∈ B
  · rw [Set.indicator_of_mem hw]
    exact (mul_le_of_le_one_left (bot_le) (prob_le_one (μ := ρ.toMeasure))).trans
      (le_add_of_nonneg_right (bot_le))
  exact (mul_le_mul_left (hg w he hw) _).trans (le_add_of_nonneg_left (bot_le))

end Walk

variable [Coupling β] in
theorem Mean.of_walk (hμ : Row β μ)
    (h : ∀ x, MeasurableSet {t | x ∈ A t})
    (hr : 1 ≤ r) (hp : 0 ≤ P)
    (hu : U ⊆ move c (box (2*r))) (hv : V ⊆ move c (box (2*r))) (ht : move c (box (2*r)) ⊆ Λ)
    (hb : ∀ x y : ↥Λ, x.val ∈ U → y.val ∈ V → Walk.averaged β ρ A x y ≤
      ENNReal.ofReal P * ENNReal.ofReal (NonGaussian.twoPoint μ (y.val-x.val))) :
    Mean β μ ρ U V A Λ r P := by
  refine Mean.of_pairs hr hp hu hv (fun x hx y hy => ?_) (fun x hx y hy => ?_)
  · exact Walk.miss_integrable hμ h (⟨x,ht (hu hx)⟩ : ↥Λ) ⟨y,ht (hv hy)⟩ ρ
  exact Walk.expected_le hμ h (⟨x,ht (hu hx)⟩ : ↥Λ) ⟨y,ht (hv hy)⟩ hp (hb _ _ hx hy)

end

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Bridge
end
