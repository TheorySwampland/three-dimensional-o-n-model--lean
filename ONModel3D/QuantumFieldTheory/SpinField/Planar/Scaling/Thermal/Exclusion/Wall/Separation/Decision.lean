module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Cylinder

/-! The minimum error over finite continuous magnetic readings is
zero exactly when the two laws of all coordinates are singular. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation

open MeasureTheory Set
open scoped ENNReal

structure Decision (I : Type*) where
  count : ℕ
  label : Fin count → I
  score : C(Fin count → ℝ, ℝ)
  range : ∀ z, score z ∈ Icc (0 : ℝ) 1

namespace Decision

variable {I : Type*} (F : Decision I) {μ ν : Measure (I → ℝ)}

def read (x : I → ℝ) := F.score (select F.label x)

theorem continuous : Continuous F.read :=
  F.score.continuous.comp (continuous_pi fun i => continuous_apply (F.label i))

theorem measurable : Measurable F.read :=
  F.score.continuous.measurable.comp (measurable_select F.label)

theorem bound (x : I → ℝ) : F.read x ∈ Icc (0 : ℝ) 1 := F.range _

theorem first (μ : Measure (I → ℝ)) [IsFiniteMeasure μ] : Integrable F.read μ :=
  Integrable.of_bound F.measurable.aestronglyMeasurable 1 (.of_forall fun x =>
    (Real.norm_of_nonneg (F.bound x).1).trans_le (F.bound x).2)

theorem second (μ : Measure (I → ℝ)) [IsFiniteMeasure μ] :
    Integrable (fun x => 1 - F.read x) μ :=
  (integrable_const _).sub (F.first μ)

def cost (μ ν : Measure (I → ℝ)) := (∫ x, F.read x ∂μ) + ∫ x, 1 - F.read x ∂ν

theorem common_le [IsFiniteMeasure μ] [IsFiniteMeasure ν] {ρ : Measure (I → ℝ)}
    (ha : ρ ≤ μ) (hb : ρ ≤ ν) : ρ.real univ ≤ F.cost μ ν := by
  have := isFiniteMeasure_of_le μ ha
  have h₁ := integral_mono_measure ha (.of_forall fun x => (F.bound x).1) (F.first μ)
  have h₂ := integral_mono_measure hb (.of_forall fun x => sub_nonneg.mpr (F.bound x).2)
    (F.second ν)
  refine le_trans ?_ (add_le_add h₁ h₂)
  rw [← integral_add (F.first ρ) (F.second ρ)]
  simp

private def from_rule {k : ℕ} (a : Fin k → I) (G : Rule k) : Decision I where
  count := k
  label := a
  score := ⟨fun z => max 0 (min 1 (3 * G.score z - 1)),by have := G.continuous; fun_prop⟩
  range := fun _ => ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩

private theorem cost_le [IsFiniteMeasure μ] [IsFiniteMeasure ν] {k : ℕ}
    (a : Fin k → I) (G : Rule k) :
    (from_rule a G).cost μ ν ≤
      (μ.map (select a)).real G.high + (ν.map (select a)).real G.low := by
  let D := from_rule a G
  have hh := G.closed_high.measurableSet
  have hl := G.closed_low.measurableSet
  rw [map_measureReal_apply (measurable_select a) hh,
    map_measureReal_apply (measurable_select a) hl,
    ← integral_indicator_one (hh.preimage (measurable_select a)),
    ← integral_indicator_one (hl.preimage (measurable_select a))]
  refine add_le_add ?_ ?_
  · refine integral_mono (D.first μ)
      ((integrable_const _).indicator (hh.preimage (measurable_select a))) fun x => ?_
    by_cases hx : x ∈ select a ⁻¹' G.high
    · rw [indicator_of_mem hx]
      exact (D.bound x).2
    rw [indicator_of_notMem hx]
    change max 0 (min 1 (3 * G.score (select a x) - 1)) ≤ 0
    have h : ¬ 1 / 3 ≤ G.score (select a x) := hx
    exact max_le le_rfl ((min_le_right ..).trans (by linarith))
  · refine integral_mono (D.second ν)
      ((integrable_const _).indicator (hl.preimage (measurable_select a))) fun x => ?_
    by_cases hx : x ∈ select a ⁻¹' G.low
    · rw [indicator_of_mem hx]
      exact sub_le_self _ (D.bound x).1
    rw [indicator_of_notMem hx]
    change 1 - max 0 (min 1 (3 * G.score (select a x) - 1)) ≤ 0
    have h : ¬ G.score (select a x) ≤ 2 / 3 := hx
    exact sub_nonpos.mpr ((le_min le_rfl (by linarith)).trans (le_max_right ..))

theorem singular_iff [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    μ.MutuallySingular ν ↔ ∀ ε > (0 : ℝ), ∃ F : Decision I, F.cost μ ν < ε := by
  constructor
  · intro h ε hε
    let δ := min (ε/2) (1/2)
    have hp : 0 < δ := by unfold δ; positivity
    have he : δ < 1 := (min_le_right ..).trans_lt (by norm_num)
    obtain ⟨k,a,G,h₁,h₂⟩ := cylinder_rule h hp he
    refine ⟨from_rule a G,(cost_le a G).trans_lt ?_⟩
    exact (add_lt_add h₁ h₂).trans_le
      ((add_le_add (min_le_left ..) (min_le_left ..)).trans_eq (add_halves ε))
  · intro h
    apply Measure.mutuallySingular_of_disjoint
    intro ρ hρ hρ'
    have := isFiniteMeasure_of_le μ hρ
    have hz : ρ.real univ = 0 := by
      by_contra hn
      obtain ⟨D,hD⟩ := h _ (lt_of_le_of_ne measureReal_nonneg (Ne.symm hn))
      exact (D.common_le hρ hρ').not_gt hD
    have h₀ : ρ univ = 0 := by rw [← ofReal_measureReal,hz,ENNReal.ofReal_zero]
    exact (Measure.measure_univ_eq_zero.mp h₀).le

end Decision
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation
