module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Decay
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Finite

/-! A single strict cut at a summable limit gives one decay factor for
all sufficiently large tori. See continuity/cut.md, lines 115–125, and
os/vector/endpoint.md, line 15. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold

open Filter MeasureTheory QuantumFieldTheory.SpinField.Critical
open scoped Topology

theorem stable_cut {N : ℕ+} {i j : Fin N} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}
    (h : i ≠ j) (hb : 0 < β) {ι : Type*} {l : Filter ι} {t : ι → ℝ} {a : ι → Side}
    (ht : Tendsto t l (𝓝 β)) (ha : Tendsto (fun k => (a k).val) l atTop)
    (hu : Tendsto (fun k => torusState N (t k) (project (a k))) l (𝓝 μ))
    (hg : ∀ x, 0 ≤ spinTwoPoint μ x) (hs : Summable (spinTwoPoint μ)) :
    ∃ (r : ℕ) (θ : ℝ), 0 ≤ θ ∧ θ < 1 ∧ Cut.ratio β μ r ≤ θ ∧
      ∀ᶠ k in l, ∀ m : ℕ, ∀ y ∈ outside (a k) (m*(r+1)),
        pair N (t k) (project (a k)) 0 y ≤ θ^m := by
  obtain ⟨r,hr⟩ := Cut.strict_ratio_of_summable hb hg hs
  obtain ⟨θ,hθ,hθ'⟩ := exists_between hr
  refine ⟨r, θ, (Cut.ratio_nonneg hb.le hg r).trans hθ.le, hθ', hθ.le, ?_⟩
  have hd := ((Cut.continuous_ratio N r).tendsto _).comp (ht.prodMk_nhds hu)
  filter_upwards [ht.eventually_const_le hb, eventually_injective ha (neighborhood (box r)),
    hd.eventually_le_const hθ] with k hk hi hl m y hy
  have hp := Cut.ratio_nonneg hk (positive_torus N hk (project (a k))).twoPoint_nonneg r
  exact (periodic_decay N hk (a k) r (periodic_cut h hk hi) m hy).trans
    (pow_le_pow_left₀ hp hl m)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold
