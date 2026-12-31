module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Continuity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Double

/-! Return to a fixed pair of finite labels after a small movement. The neighborhood is uniform even when the set of end words is infinite. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Perturb

open Cut
open Filter
open scoped RealInnerProductSpace Ring Topology

variable {κ ι τ : Type} [Fintype κ] [Fintype ι] [Fintype τ]
    {a : ι → Label} {b : τ → Label} {c d : κ → Combination}
    {u : κ → ι → ℝ} {v : κ → τ → ℝ}

variable {I : Type*} {l : Filter I} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : I → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    {x : ∀ i, Label → H i} {x₀ : Label → E}
    {U : I → κ → ι → ℝ} {V : I → κ → τ → ℝ}
    (hx : ∀ s t, Tendsto (fun i => ⟪x i s,x i t⟫) l (𝓝 ⟪x₀ s,x₀ t⟫))
    (hu : ∀ j k, Tendsto (fun i => U i j k) l (𝓝 (u j k)))
    (hv : ∀ j k, Tendsto (fun i => V i j k) l (𝓝 (v j k)))

include hx hu hv

theorem fixed_list
    (hg : IsUnit (gram (evaluate x₀) (list a u) (list b v)))
    {T : ∀ i, H i →L[ℝ] H i} {r : ℝ} (hr : 0 < r)
    {W : Label → Label → ℝ} (hw : ∀ s t, 0 ≤ W s t)
    (he : ∀ᶠ i in l, ∀ s t n, ‖⟪x i s,(scene (T i) (evaluate (x i))
      (list a (U i)) (list b (V i))).chain n (x i t)⟫‖ ≤ W s t * r^n) :
    ∃ W' : Label → Label → ℝ, (∀ s t, 0 ≤ W' s t) ∧
      ∀ᶠ i in l, ∀ s t n, ‖⟪x i s,(scene (T i) (evaluate (x i))
        (list a u) (list b v)).chain n (x i t)⟫‖ ≤ W' s t * (2*r)^n := by
  let A (j : Index κ ι τ) := a j.2.2.2
  let B (j : Index κ ι τ) := b j.2.2.1
  have hs := eventually_small hr hw A B (difference_limit hx hu hv hg)
  refine ⟨bound W A B,bound_nonneg hw A B,?_⟩
  filter_upwards [hs,he] with i hi h
  exact (change (x i) (T i) a b (U i) u (V i) v).decay hr hw hi h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Perturb
end
