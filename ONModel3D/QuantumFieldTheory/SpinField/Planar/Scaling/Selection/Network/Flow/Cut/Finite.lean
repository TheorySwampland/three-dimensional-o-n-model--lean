module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Window

/-! Use one bound and one neighborhood for a finite family of clipped radial tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {I P E W Ω : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {H : I → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]

namespace Window

variable {l : Filter I} {u : ∀ i, P → H i} {u₀ : P → E}
    {μ : I → Measure Ω} {test : ∀ i, (Ω → ℝ) → H i → Prop}
    {X : I → W → Ω → ℝ} {v : ∀ i, W → H i} {v₀ : W → E}

theorem finite (h : Window l u u₀ μ test X v v₀)
    (hp : ∀ p, Tendsto (fun i => ⟪u i p,u i p⟫_ℝ) l (𝓝 ⟪u₀ p,u₀ p⟫_ℝ))
    {ι : Type*} [Fintype ι] (x : ι → P) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ ∃ f : ∀ i, ι → H i, ∀ᶠ i in l,
      ∀ j, Bounded (test i) L (f i j) ∧ ‖u i (x j)-f i j‖ ≤ ε := by
  classical
  choose K hK he using fun j => h.approximate (x j) (hp (x j)) hε
  let R (i : I) (j : ι) (y : H i) := Bounded (test i) (K j) y ∧ ‖u i (x j)-y‖ ≤ ε
  let f (i : I) (j : ι) := Classical.epsilon (R i j)
  refine ⟨∑ j, K j,Finset.sum_nonneg fun j _ => hK j,f,?_⟩
  filter_upwards [eventually_all.mpr he] with i hi j
  have hr : R i j (f i j) := Classical.epsilon_spec (hi j)
  obtain ⟨⟨Y,hY,hb⟩,hy⟩ := hr
  exact ⟨⟨Y,hY,fun ω => (hb ω).trans (Finset.single_le_sum (f := K)
    (fun k _ => hK k) (Finset.mem_univ j))⟩,hy⟩

end Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut
end
