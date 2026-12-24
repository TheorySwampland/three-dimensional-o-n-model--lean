module

public import ONModel3D.StatisticalMechanics.Stiffness.Span.Link
public import ONModel3D.StatisticalMechanics.Stiffness.Span.Pinning
public import ONModel3D.StatisticalMechanics.Stiffness.Span.Slope
public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Local
public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Phase

/-! The representatives of the bonds and the weights of the detours of an aligned
phase have all properties of continuity/span.md sections 3 and 4, at one scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span

open MeasureTheory
open Color (amplitude covariance shade cover IsAligned)
open Mark (Axes)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The truncated two-point functions of both colours decay in the mean. -/
theorem hasDecay (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) :
    HasDecay β E ν E.p ∧ HasDecay β E ν E.q := by
  obtain ⟨e, -, hs, -⟩ := Compact.exists_direction hβ hν ha
  obtain ⟨c, hc, h⟩ := Frozen.exists_covariance_decay N hβ ha.positive 0
  have key (u : Spin N) (hu : ⟪E.p, magnetization ν⟫_ℝ ≤ ⟪u.val, magnetization ν⟫_ℝ)
      (he : ∀ σ, amplitude u.val (cover E σ) = amplitude u.val σ) : HasDecay β E ν u.val := by
    refine ⟨9, c, hc, fun x z => ?_⟩
    have h1 := h ν e u 0 hs le_rfl hu x z
    simp only [Frozen.frozenCovariance, zero_mul] at h1
    rw [shade_eq, integral_map (Color.continuous_cover E).measurable.aemeasurable
      (measurable_covariance hβ.le u.val x z).aestronglyMeasurable]
    simp only [he]
    exact h1
  exact ⟨key (Local.axisP E) le_rfl (Color.amplitude_p_cover E),
    key (Local.axisQ E) ha.equal.le (Color.amplitude_q_cover E)⟩

/-- The results of continuity/span.md for an aligned phase. -/
theorem exists_span (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) :
    ∃ n : ℕ, 4 ≤ n ∧ HasSpan β E ν n := by
  obtain ⟨J, hJ⟩ := Stem.isLocal hβ hν ha (1 / 200) (by norm_num)
  let n := 771 * (2 * J + 1)
  have hn : 4 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hpos := Color.isPositive hβ hν ha
  have ht := Retain.hasPowerTail hβ hν ha
  have hd := hasDecay hβ hν ha
  have hj : HasJointTail β E ν n := jointTail hβ hpos rfl hJ
  have hm := hj.moments hβ.le hn1
  exact ⟨n, hn, {
    positive := hpos
    measurable := measurable_cost hβ.le E hn1
    measurable_raised := measurable_raisedCost hβ.le E hn1
    tail := hj
    moment := hm
    bond := joinsBonds hβ hn hpos
    site := joinsSites hβ hn hpos
    pinning := hasPinning hβ hn1 hpos hm hd.1 hd.2 ht.1 ht.2
    slope := hasSlopes hβ hn1 hpos hm hd.1 hd.2 ht.1 ht.2 }⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span
end
