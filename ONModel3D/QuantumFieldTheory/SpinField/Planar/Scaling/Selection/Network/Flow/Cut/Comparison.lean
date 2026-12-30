module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Stable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Continuity

/-! The measured table controls a finite symmetric subtraction on any fixed list of labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut

open Filter
open scoped Topology Ring InnerProductSpace

variable {κ ι σ I E P : Type*} [Fintype κ] [Fintype ι] [Fintype σ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {H : I → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]

namespace Stable

variable {l : Filter I} {r : ℝ} {T : ∀ i, H i →L[ℝ] H i} {T₀ : E →L[ℝ] E}
    {u : ∀ i, P → H i} {u₀ : P → E} {c d : κ → P}

theorem comparison [∀ i, CompleteSpace (H i)] (h : Stable l r T T₀ u u₀ c d)
    (x : ι → P) (w : ι → ℝ) :
    Mark.Comparison l r (fun i => scene (T i) (u i) c d) (scene T₀ u₀ c d)
      (fun i => weighted (u i ∘ x) w) (weighted (u₀ ∘ x) w)
      (fun i => probe (u i ∘ x)) (probe (u₀ ∘ x)) := by
  refine ⟨?_,?_,?_,?_⟩
  · have hv := h.varies (Sum.elim d x) (Sum.elim c x)
    have hp := hv.pre (pack_tendsto h.inverse_tendsto w)
    have he := hp.post (ContinuousLinearMap.compL ℝ _ _ _ (unpack κ ι).toContinuousLinearMap)
    have hg (i) : (scene (T i) (u i) c d).entries (weighted (u i ∘ x) w)
        ((scene (T i) (u i) c d).g.prod (probe (u i ∘ x))) = _ :=
      funext (scene_entries (T i) (u i) c d x w)
    have hg₀ : (scene T₀ u₀ c d).entries (weighted (u₀ ∘ x) w)
        ((scene T₀ u₀ c d).g.prod (probe (u₀ ∘ x))) = _ :=
      funext (scene_entries T₀ u₀ c d x w)
    simp only [hg,hg₀]
    exact he
  · simp only [scene_ground]
    exact tendsto_comp tendsto_const_nhds
      (tendsto_comp (h.pair_tendsto (Sum.elim d x) x) tendsto_const_nhds)
  · filter_upwards [h.nearby] with i hi
    exact hi.2.2.observed hi.1 hi.2.1 x w
  filter_upwards [h.nearby] with i hi
  exact hi.1.sub (expansion_symm _ _)

theorem norm [l.NeBot] [∀ i, CompleteSpace (H i)] (h : Stable l r T T₀ u u₀ c d)
    {q : ℝ} (hr : 0 < r) (hq : r < q) {x : ι → P} {w : ι → ℝ}
    (ha : ‖T₀-expansion (u₀ ∘ x) w‖ < q) :
    ∀ᶠ i in l, ‖T i-expansion (u i ∘ x) w‖ ≤ q :=
  (h.comparison x w).eventually_norm_le hr hq ha

end Stable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut
end
