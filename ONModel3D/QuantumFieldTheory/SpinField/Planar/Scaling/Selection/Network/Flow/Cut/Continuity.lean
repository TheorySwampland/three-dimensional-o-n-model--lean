module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Endpoint

/-! A strict reference bound persists when the marked table varies continuously and has a uniform geometric majorant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut

open Filter
open scoped Topology

namespace Mark

variable {I E K U : Type*} {H : I → Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Only the finite groups of endpoints need uniform control.
The unshifted entry is a separate continuous reading. -/
structure Comparison (l : Filter I) (r : ℝ)
    (a : ∀ i, Mark (H i) K) (a₀ : Mark E K)
    (b : ∀ i, U →L[ℝ] H i) (b₀ : U →L[ℝ] E)
    (c : ∀ i, H i →L[ℝ] U) (c₀ : E →L[ℝ] U) : Prop where
  table : Varies l r (fun i => (a i).entries (b i) ((a i).g.prod (c i)))
    (a₀.entries b₀ (a₀.g.prod c₀))
  ground : Tendsto (fun i => ((a i).g.prod (c i)).comp (b i)) l (𝓝 ((a₀.g.prod c₀).comp b₀))
  observed : ∀ᶠ i in l, (a i).Observed (b i) (c i) r
  symmetric : ∀ᶠ i in l, Symmetric ((a i).T - (b i).comp (c i))

variable {l : Filter I} {r q : ℝ} {a : ∀ i, Mark (H i) K} {a₀ : Mark E K}
    {b : ∀ i, U →L[ℝ] H i} {b₀ : U →L[ℝ] E} {c : ∀ i, H i →L[ℝ] U} {c₀ : E →L[ℝ] U}

theorem Comparison.varies (h : Comparison l r a a₀ b b₀ c c₀) (hr : 0 < r) :
    Varies l r (fun i => ((a i).feedback (b i) (c i)).kernel)
      (a₀.feedback b₀ c₀).kernel := by
  have ht : Tendsto (fun i => (a i).g.comp (b i)) l (𝓝 (a₀.g.comp b₀)) :=
    tendsto_comp (tendsto_const_nhds (x := ContinuousLinearMap.fst ℝ K U)) h.ground
  simp only [Mark.kernel]
  exact h.table.block hr h.ground ht

theorem Comparison.eventually_norm_le [l.NeBot] (h : Comparison l r a a₀ b b₀ c c₀)
    (hr : 0 < r) (hq : r < q) (ha : ‖a₀.T - b₀.comp c₀‖ < q) :
    ∀ᶠ i in l, ‖(a i).T - (b i).comp (c i)‖ ≤ q := by
  have hs : ∀ᶠ i in l, Symmetric ((a i).feedback (b i) (c i)).full := by
    simp only [full_eq]
    exact h.symmetric
  have he : ∀ᶠ i in l, ((a i).feedback (b i) (c i)).Endpoints r := by
    filter_upwards [h.observed,h.table.eventually] with i ho ht
    exact ho.endpoints hr ht
  rw [← full_eq] at ha
  have hn := Feedback.eventually_norm_le _ _ hr hq ha (h.varies hr).approaches hs he
  simpa only [full_eq] using hn

end Mark

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut
end
