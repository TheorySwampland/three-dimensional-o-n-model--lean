module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Sample
public import Mathlib.Probability.Independence.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Trial.Count

/-! The finite averaging hypothesis in terms of the ordinary walk
alone. All repeated visits and both endpoints are counted, with
the true record chosen before the walk is revealed. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

noncomputable section

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian (betaChi twoPoint)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph ordinary ordinary_total response_le_twoPoint)
open NonGaussian.Bridge.Prediction (observedSites misses through visits through_add)
open NonGaussian.Bridge.Trial (passed weighted passed_measurable average_passed)
open scoped ENNReal
variable {Λ U V : Finset Site} {r : ℕ} {c : Site} {P : ℝ}
    {μ : ProbabilityMeasure (SpinConfiguration 2)}
    {Ω : Type} [MeasurableSpace Ω] {ρ : ProbabilityMeasure Ω}
    {A : Ω → Finset Site}

namespace Walk

def clear (A : Ω → Finset Site) (w : List ↥Λ) : Set Ω :=
  {t | ∀ x ∈ w, x.val ∉ A t}

theorem measurable_clear (h : ∀ x, MeasurableSet {t | x ∈ A t}) (w : List ↥Λ) :
    MeasurableSet (clear A w) := by
  have he : clear A w = ⋂ x ∈ w, {t | x.val ∈ A t}ᶜ := by
    ext t
    simp [clear]
  rw [he]
  exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun _ => (h x.val).compl

local notation "G" => freeGraph betaChi_pos.le Λ

omit [MeasurableSpace Ω] in
theorem unpinned (A : Ω → Finset Site) (t : Ω) (x y : ↥Λ) :
    misses G (observedSites Λ (A t)) x y = passed (clear A) (ordinary G 1 x y) t := by
  rw [← ENNReal.add_right_inj
    (NonGaussian.Bridge.Prediction.finite G (observedSites Λ (A t)) x y).1,
    through_add,← ordinary_total G zero_le_one,through,passed,← tsum_add]
  refine tsum_congr fun w => ?_
  have he : t ∈ clear A w ↔ ∀ i ∈ w, i ∉ observedSites Λ (A t) := by simp [clear]
  by_cases h : t ∈ clear A w
  · rw [visits,ite_eq_left (he.mp h),Set.indicator_of_mem h,zero_add]
  rw [visits,ite_eq_right (mt he.mpr h),Set.indicator_of_notMem h,add_zero]

def averaged (ρ : ProbabilityMeasure Ω) (A : Ω → Finset Site) (x y : ↥Λ) :=
  weighted (fun w => ρ.toMeasure (clear A w)) (ordinary G 1 x y)

theorem averaged_eq (h : ∀ x, MeasurableSet {t | x ∈ A t}) (x y : ↥Λ) :
    (∫⁻ t, misses G (observedSites Λ (A t)) x y ∂ρ.toMeasure) = averaged ρ A x y := by
  simp_rw [unpinned]
  exact average_passed _ (measurable_clear h) _

theorem measurable_misses (h : ∀ x, MeasurableSet {t | x ∈ A t}) (x y : ↥Λ) :
    Measurable (fun t => misses G (observedSites Λ (A t)) x y) := by
  simp_rw [unpinned]
  exact passed_measurable (measurable_clear h) _

theorem normalized (μ : ProbabilityMeasure (SpinConfiguration 2))
    (h : ∀ x, MeasurableSet {t | x ∈ A t}) (x y : ↥Λ) :
    (∫ t, miss μ (A t) x.val y.val Λ ∂ρ.toMeasure) =
      (averaged ρ A x y).toReal / twoPoint μ (y.val-x.val) := by
  have hp (t) := (NonGaussian.Bridge.Prediction.finite G (observedSites Λ (A t)) x y).2
  simp_rw [miss_at μ _ x y,Channel.fraction]
  rw [integral_div,integral_toReal (measurable_misses h x y).aemeasurable
    (ae_of_all _ fun t => lt_top_iff_ne_top.mpr (hp t)),averaged_eq h]

theorem miss_integrable (hμ : IsFreeBoundaryState betaChi μ)
    (h : ∀ x, MeasurableSet {t | x ∈ A t}) (x y : ↥Λ) (ρ : ProbabilityMeasure Ω) :
    Integrable (fun t => miss μ (A t) x.val y.val Λ) ρ.toMeasure := by
  have hm : Measurable (fun t => miss μ (A t) x.val y.val Λ) := by
    simp_rw [miss_at μ _ x y,Channel.fraction]
    exact (measurable_misses h x y).ennreal_toReal.div_const _
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun t => ?_)
  have he := miss_bounds hμ (A t) x.val y.val Λ
  rw [Real.norm_eq_abs,abs_of_nonneg he.1]
  exact he.2

theorem expected_le (hμ : IsFreeBoundaryState betaChi μ)
    (h : ∀ x, MeasurableSet {t | x ∈ A t}) (x y : ↥Λ) (hp : 0 ≤ P)
    (hb : averaged ρ A x y ≤ ENNReal.ofReal P * ENNReal.ofReal (twoPoint μ (y.val-x.val))) :
    (∫ t, miss μ (A t) x.val y.val Λ ∂ρ.toMeasure) ≤ P := by
  rw [normalized μ h]
  have he := (NonGaussian.Bridge.response_nonneg G 1 x y).trans
    (response_le_twoPoint hμ le_rfl x y)
  rcases he.eq_or_lt with h₀ | h₀
  · rwa [← h₀,div_zero]
  rw [div_le_iff₀ h₀]
  have hm := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top) hb
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hp,ENNReal.toReal_ofReal he] at hm

/-- Split before averaging. The exception is charged in the
ordinary path law, while the probability of missing any other
supported word is charged under the independent plan. -/
theorem split (hμ : IsFreeBoundaryState betaChi μ) (x y : ↥Λ)
    (B : Set (List ↥Λ)) {P₁ P₂ : ℝ} (h₁ : 0 ≤ P₁) (h₂ : 0 ≤ P₂)
    (hb : (∑' w, B.indicator (ordinary G 1 x y) w) ≤ ENNReal.ofReal P₁ *
      ENNReal.ofReal (twoPoint μ (y.val-x.val)))
    (hg : ∀ w, ordinary G 1 x y w ≠ 0 → w ∉ B →
      ρ.toMeasure (clear A w) ≤ ENNReal.ofReal P₂) :
    averaged ρ A x y ≤ ENNReal.ofReal (P₁ + P₂) * ENNReal.ofReal (twoPoint μ (y.val-x.val)) := by
  rw [ENNReal.ofReal_add h₁ h₂,add_mul]
  have hh := ENNReal.ofReal_le_ofReal (response_le_twoPoint hμ le_rfl x y)
  rw [← ordinary_total G zero_le_one] at hh
  refine le_trans ?_ (add_le_add hb (mul_le_mul_right hh _))
  rw [← ENNReal.tsum_mul_left,← tsum_add]
  unfold averaged weighted
  refine tsum_le_tsum fun w => ?_
  by_cases he : ordinary G 1 x y w = 0
  · rw [he,mul_zero]
    exact bot_le
  by_cases hw : w ∈ B
  · rw [Set.indicator_of_mem hw]
    exact (mul_le_of_le_one_left (bot_le) (prob_le_one (μ := ρ.toMeasure))).trans
      (le_add_of_nonneg_right (bot_le))
  exact (mul_le_mul_left (hg w he hw) _).trans (le_add_of_nonneg_left (bot_le))

/-- A block counted on a fixed path may itself use neighbouring
choices to remove collisions. It suffices that the selected
blocks have independent failure events. -/
theorem independent {ι : Type} (w : List ↥Λ) {B : Finset ι} {E : ι → Set Ω}
    {p : ι → ℝ} {b : ℝ} (he : ProbabilityTheory.iIndepSet E ρ.toMeasure)
    (hh : ∀ i ∈ B, ∀ t ∉ E i, ∃ x ∈ w, x.val ∈ A t)
    (hp : ∀ i ∈ B, ρ.toMeasure.real (E i) ≤ 1 - p i)
    (hb : b ≤ ∑ i ∈ B, p i) :
    ρ.toMeasure (clear A w) ≤ ENNReal.ofReal (Real.exp (-b)) := by
  have hs : clear A w ⊆ ⋂ i ∈ B, E i := by
    intro t ht
    refine Set.mem_iInter.mpr (fun i => Set.mem_iInter.mpr (fun hi => ?_))
    by_contra hn
    obtain ⟨x,hx,hA⟩ := hh i hi t hn
    exact ht x hx hA
  refine (measure_mono hs).trans ?_
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    he.meas_biInter,ENNReal.toReal_prod,ENNReal.toReal_ofReal (Real.exp_pos _).le]
  refine le_trans ?_ (Real.exp_le_exp.mpr (neg_le_neg hb))
  rw [← sum_neg_distrib,Real.exp_sum]
  refine prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg) fun i hi => ?_
  exact (hp i hi).trans (by simpa [sub_eq_add_neg,add_comm] using Real.add_one_le_exp (-p i))

end Walk

theorem Mean.of_walk (hμ : IsFreeBoundaryState betaChi μ)
    (h : ∀ x, MeasurableSet {t | x ∈ A t})
    (hr : 1 ≤ r) (hp : 0 ≤ P)
    (hu : U ⊆ move c (box (2*r))) (hv : V ⊆ move c (box (2*r))) (ht : move c (box (2*r)) ⊆ Λ)
    (hb : ∀ x y : ↥Λ, x.val ∈ U → y.val ∈ V → Walk.averaged ρ A x y ≤
      ENNReal.ofReal P * ENNReal.ofReal (twoPoint μ (y.val-x.val))) :
    Mean μ ρ U V A Λ r P := by
  refine Mean.of_pairs hr hp hu hv (fun x hx y hy => ?_) (fun x hx y hy => ?_)
  · exact Walk.miss_integrable hμ h (⟨x,ht (hu hx)⟩ : ↥Λ) ⟨y,ht (hv hy)⟩ ρ
  exact Walk.expected_le hμ h (⟨x,ht (hu hx)⟩ : ↥Λ) ⟨y,ht (hv hy)⟩ hp (hb _ _ hx hy)


/-- One may select the independent blocks separately for each
supported word. The plan itself is sampled from the original law. -/
theorem Mean.of_blocks (hμ : IsFreeBoundaryState betaChi μ)
    (h : ∀ x, MeasurableSet {t | x ∈ A t})
    (hr : 1 ≤ r) {δ b : ℝ} (hδ : 0 ≤ δ) (hp : δ + Real.exp (-b) ≤ P)
    (hu : U ⊆ move c (box (2*r))) (hv : V ⊆ move c (box (2*r))) (ht : move c (box (2*r)) ⊆ Λ)
    (hb : ∀ x y : ↥Λ, x.val ∈ U → y.val ∈ V → ∃ B : Set (List ↥Λ),
      (∑' w, B.indicator (ordinary (freeGraph betaChi_pos.le Λ) 1 x y) w) ≤
        ENNReal.ofReal δ * ENNReal.ofReal (twoPoint μ (y.val-x.val)) ∧
      ∀ w, ordinary (freeGraph betaChi_pos.le Λ) 1 x y w ≠ 0 → w ∉ B →
        ∃ (ι : Type) (s : Finset ι) (E : ι → Set Ω) (p : ι → ℝ),
          ProbabilityTheory.iIndepSet E ρ.toMeasure ∧
          (∀ i ∈ s, ∀ t ∉ E i, ∃ z ∈ w, z.val ∈ A t) ∧
          (∀ i ∈ s, ρ.toMeasure.real (E i) ≤ 1 - p i) ∧ b ≤ ∑ i ∈ s, p i) :
    Mean μ ρ U V A Λ r P := by
  refine Mean.of_walk hμ h hr ((add_nonneg hδ (Real.exp_pos _).le).trans hp) hu hv ht
    (fun x y hx hy => ?_)
  obtain ⟨B,he,hg⟩ := hb x y hx hy
  refine le_trans (Walk.split hμ x y B hδ (Real.exp_pos (-b)).le he ?_)
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal hp) _)
  intro w hw hv
  obtain ⟨ι,s,E,p,hi,hh,hd,hs⟩ := hg w hw hv
  exact Walk.independent w hi hh hd hs

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
