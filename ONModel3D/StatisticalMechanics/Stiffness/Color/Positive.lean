module

public import ONModel3D.StatisticalMechanics.Stiffness.Color.Environment
public import ONModel3D.StatisticalMechanics.Stiffness.Retain.Result
public import ONModel3D.StatisticalMechanics.Stiffness.Span.Tail

/-! In almost every environment of an aligned phase the amplitudes, the mean signs
and the heights of both colours are positive at zero field. This follows from the
power bound for small heights, continuity/road.md, section 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color

open Filter MeasureTheory
open Mark (Axes)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {v : SpinSpace N}

/-- A power bound for small heights excludes vanishing heights. -/
theorem ae_height_pos (h : Retain.HasPowerTail β E ν v) :
    ∀ᵐ η ∂(shade E ν).toMeasure, ∀ x, 0 < height β 0 (amplitude v η) x := by
  obtain ⟨C, c, hc, -, hb⟩ := h
  refine ae_all_iff.mpr fun x => ?_
  have h1 : Tendsto (fun t : ℝ => C * t ^ c) (𝓝[>] 0) (𝓝 0) := by
    have h2 := ((Real.continuousAt_rpow_const 0 c (.inr hc.le)).tendsto.const_mul C).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [Real.zero_rpow hc.ne', mul_zero] at h2
  have h3 : (shade E ν).toMeasure.real {η | ¬ 0 < height β 0 (amplitude v η) x} = 0 := by
    refine le_antisymm (ge_of_tendsto h1 ?_) measureReal_nonneg
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (measureReal_mono fun η hη => (not_lt.mp hη).trans_lt ht).trans (hb x t ht)
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h3

/-- All heights of both colours are positive in almost every environment. -/
theorem isPositive (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) :
    Span.IsPositive β E ν := by
  have h := Retain.hasPowerTail hβ hν ha
  filter_upwards [ae_height_pos h.1, ae_height_pos h.2] with η h1 h2 z
  exact ⟨h1 z, h2 z⟩

theorem positive_of_height {a : Site → ℝ} {x : Site} (ha : 0 ≤ a x) (h : 0 < height β 0 a x) :
    0 < a x ∧ 0 < magnet β 0 a x := by
  have hm : 0 < magnet β 0 a x := pos_of_mul_pos_right h ha
  exact ⟨pos_of_mul_pos_left h hm.le, hm⟩

/-- Amplitudes, mean signs and heights of both colours are positive at almost
every configuration of an aligned phase. -/
theorem ae_positive (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) :
    ∀ᵐ σ ∂ν.toMeasure, ∀ x,
      (0 < amplitude E.p σ x ∧ 0 < magnet β 0 (amplitude E.p σ) x ∧
        0 < height β 0 (amplitude E.p σ) x) ∧
      0 < amplitude E.q σ x ∧ 0 < magnet β 0 (amplitude E.q σ) x ∧
        0 < height β 0 (amplitude E.q σ) x := by
  filter_upwards [Span.ae_cover (isPositive hβ hν ha)] with σ h x
  have h1 := h x
  rw [amplitude_p_cover, amplitude_q_cover] at h1
  have h2 := positive_of_height (amplitude_nonneg _ σ x) h1.1
  have h3 := positive_of_height (amplitude_nonneg _ σ x) h1.2
  exact ⟨⟨h2.1, h2.2, h1.1⟩, h3.1, h3.2, h1.2⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color
end
