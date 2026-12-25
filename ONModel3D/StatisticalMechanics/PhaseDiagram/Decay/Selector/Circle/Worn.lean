module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Time

/-! The times of one bridge weighted with the product of the times at marked sites, and
the splitting at the first mark for complex functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle

open MeasureTheory Set
open scoped ENNReal
open Graph.Bridge

variable {I E ι : Type} [Fintype I] [Fintype E] [DecidableEq I] {u v : E → I}
  {J : E → ℝ} {A : (I → ℝ) → ℝ≥0∞} {Ψ : (I → ℝ) → ℂ} {x : ι → I} {B : Finset ι}

/-- The times of a bridge from `y` to `z` with the weight of its times at the marks `B`. -/
def worn (u v : E → I) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (x : ι → I) (B : Finset ι) (y z : I) :
    Measure (I → ℝ) := (link u v hJ y z).withDensity fun T => ∏ l ∈ B, spent x l T

theorem lintegral_worn (hJ : ∀ e, 0 ≤ J e) (x : ι → I) (B : Finset ι) (y z : I)
    (hA : Measurable A) : ∫⁻ T, A T ∂worn u v hJ x B y z =
      ∫⁻ T, (∏ l ∈ B, spent x l T) * A T ∂link u v hJ y z :=
  lintegral_withDensity_eq_lintegral_mul _ (measurable_spents x B) hA

theorem worn_empty (hJ : ∀ e, 0 ≤ J e) (x : ι → I) (y z : I) :
    worn u v hJ x ∅ y z = link u v hJ y z := by
  simp [worn]

theorem worn_le (hJ : ∀ e, 0 ≤ J e) (x : ι → I) (B : Finset ι) (y z : I) :
    worn u v hJ x B y z ≤ link u v hJ y z := by
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [worn, withDensity_apply _ hs]
  refine (lintegral_mono_ae (g := fun _ => 1) (ae_restrict_of_ae ?_)).trans_eq (setLIntegral_one s)
  filter_upwards [raw_below (graph u v J hJ) (Pi.single y 1) (Pi.single z 1)] with T hT
  exact Finset.prod_le_one fun l _ => ENNReal.ofReal_le_one.mpr (hT (x l)).le

instance (hJ : ∀ e, 0 ≤ J e) (x : ι → I) (B : Finset ι) (y z : I) :
    IsFiniteMeasure (worn u v hJ x B y z) := isFiniteMeasure_of_le _ (worn_le hJ x B y z)

theorem worn_nonneg (hJ : ∀ e, 0 ≤ J e) (x : ι → I) (B : Finset ι) (y z : I) :
    ∀ᵐ T ∂worn u v hJ x B y z, 0 ≤ T :=
  (withDensity_absolutelyContinuous _ _).ae_le (link_nonneg hJ y z)

variable [DecidableEq ι]

/-- The times after the first mark `j`, added to the times before it. -/
def broken (u v : E → I) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (x : ι → I) (B : Finset ι) (y z : I)
    (j : ι) : Measure (I → ℝ) :=
  ((link u v hJ y (x j)).prod (worn u v hJ x (B.erase j) (x j) z)).map fun p => p.1 + p.2

theorem lintegral_broken (hJ : ∀ e, 0 ≤ J e) (x : ι → I) (B : Finset ι) (y z : I) (j : ι)
    (hA : Measurable A) : ∫⁻ T, A T ∂broken u v hJ x B y z j =
      ∫⁻ T, ∫⁻ S, (∏ l ∈ B.erase j, spent x l S) * A (T + S)
        ∂link u v hJ (x j) z ∂link u v hJ y (x j) := by
  have hs : Measurable fun p : (I → ℝ) × (I → ℝ) => p.1 + p.2 := measurable_fst.add measurable_snd
  rw [broken, lintegral_map hA hs, lintegral_prod (fun p : (I → ℝ) × (I → ℝ) => A (p.1 + p.2)) (hA.comp hs).aemeasurable]
  exact lintegral_congr fun T => lintegral_worn hJ x _ _ _ (hA.comp (measurable_const_add T))

/-- The splitting at the first mark as an identity of measures. -/
theorem worn_broken (hJ : ∀ e, 0 ≤ J e) (x : ι → I) (hB : B.Nonempty) (y z : I) :
    (worn u v hJ x B y z).restrict (below 1) =
      (∑ j ∈ B, broken u v hJ x B y z j).restrict (below 1) := by
  refine Measure.ext fun s hs => ?_
  have hS : MeasurableSet (s ∩ below 1) := hs.inter (measurableSet_below 1)
  have hA : Measurable ((s ∩ below 1).indicator fun _ : I → ℝ => (1 : ℝ≥0∞)) :=
    measurable_const.indicator hS
  have h := first_mark (u := u) (v := v) hJ x B hB y z hA fun T hT =>
    indicator_of_notMem (fun h' : T ∈ s ∩ below 1 => hT h'.2) _
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs, sum_apply]
  have hm (μ : Measure (I → ℝ)) : μ (s ∩ below 1) =
      ∫⁻ T, (s ∩ below 1).indicator (fun _ => 1) T ∂μ := by
    rw [lintegral_indicator_const hS, one_mul]
  rw [hm, lintegral_worn hJ x B y z hA, h]
  exact Finset.sum_congr rfl fun j _ => by rw [hm, lintegral_broken hJ x B y z j hA]

/-- The splitting at the first mark for a complex function. -/
theorem worn_first (hJ : ∀ e, 0 ≤ J e) (x : ι → I) (hB : B.Nonempty) (y z : I)
    (hΨ : Measurable Ψ) (hi : Integrable Ψ (worn u v hJ x B y z))
    (h₀ : ∀ T, T ∉ below 1 → Ψ T = 0) :
    (∀ j ∈ B, Integrable (fun p : (I → ℝ) × (I → ℝ) => Ψ (p.1 + p.2))
      ((link u v hJ y (x j)).prod (worn u v hJ x (B.erase j) (x j) z))) ∧
    ∫ T, Ψ T ∂worn u v hJ x B y z = ∑ j ∈ B, ∫ T, ∫ S, Ψ (T + S)
      ∂worn u v hJ x (B.erase j) (x j) z ∂link u v hJ y (x j) := by
  have hs : Measurable fun p : (I → ℝ) × (I → ℝ) => p.1 + p.2 := measurable_fst.add measurable_snd
  have hr (μ : Measure (I → ℝ)) : ∫ T, Ψ T ∂μ = ∫ T in below 1, Ψ T ∂μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero h₀).symm
  have hn : Measurable fun T => ‖Ψ T‖ₑ := hΨ.eNorm
  have hb (j : ι) (hj : j ∈ B) : Integrable Ψ (broken u v hJ x B y z j) := by
    refine ⟨hΨ.aestronglyMeasurable, ?_⟩
    have hf := first_mark (u := u) (v := v) hJ x B hB y z hn fun T hT => by rw [h₀ T hT, eNorm_zero]
    rw [← lintegral_worn hJ x B y z hn] at hf
    rw [HasFiniteIntegral, lintegral_broken hJ x B y z j hn]
    exact ((Finset.single_le_sum (fun _ _ => zero_le) hj).trans_eq hf.symm).trans_lt hi.2
  have hp (j : ι) (hj : j ∈ B) := (integrable_map_measure hΨ.aestronglyMeasurable hs.aemeasurable).mp
    (hb j hj)
  refine ⟨hp, ?_⟩
  rw [hr, worn_broken hJ x hB, ← hr, integral_finsetSum_measure hb]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [broken, integral_map hs.aemeasurable hΨ.aestronglyMeasurable]
  exact integral_prod _ (hp j hj)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle
end
