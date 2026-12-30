module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Continuity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Family

/-! Transfer the bounds at the high cutoff, away from the vacuum, and on the even sector in a common neighborhood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut

open Filter

namespace Mark

variable {I E K U : Type*} {H : I → Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup U] [NormedSpace ℝ U]

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    {l : Filter I} [l.NeBot] {r q q₀ θ θe L M ε : ℝ} {a : ∀ i, Mark (H i) K} {a₀ : Mark E K}
    {b : ∀ i, U →L[ℝ] H i} {b₀ : U →L[ℝ] E} {c : ∀ i, H i →L[ℝ] U} {c₀ : E →L[ℝ] U}
    {d : ∀ i, V →L[ℝ] H i} {d₀ : V →L[ℝ] E} {e : ∀ i, H i →L[ℝ] V} {e₀ : E →L[ℝ] V}
    {B : ∀ i, (ι → ℝ) →L[ℝ] H i} {B₀ : (ι → ℝ) →L[ℝ] E} {G₀ : E →L[ℝ] ι → ℝ}
    {v : ∀ i, H i} {P : ∀ i, Submodule ℝ (H i)} {f g : ∀ i, ι → H i}

theorem quantitative (hr : 0 < r) (hq : r < q₀) (hq' : q < 1)
    (hθ : r < θ) (he : r < θe)
    (ht : Comparison l r a a₀ B B₀ (fun i => probe (g i)) G₀)
    (hv : Comparison l r a a₀ b b₀ c c₀)
    (hp : Comparison l r a a₀ d d₀ e e₀)
    (ht₀ : ‖a₀.T-B₀.comp G₀‖ < q₀)
    (hv₀ : ‖a₀.T-b₀.comp c₀‖ < θ)
    (hp₀ : ‖a₀.T-d₀.comp e₀‖ < θe)
    (hs : ∀ᶠ i in l, Symmetric (a i).T) (hx : ∀ᶠ i in l, (a i).T (v i) = v i)
    (hi : ∀ᶠ i in l, ∀ x ∈ P i, (a i).T x ∈ P i)
    (hk : ∀ᶠ i in l, Kills ((b i).comp (c i)) (v i) ⊤)
    (hk' : ∀ᶠ i in l, Kills ((d i).comp (e i)) (v i) (P i))
    (hm : 0 ≤ M) (hb : ∀ᶠ i in l, ‖B i‖ ≤ M)
    (hl : 0 ≤ L) (hε : 0 ≤ ε) (hf : ∀ᶠ i in l, ∀ j, ‖g i j-f i j‖ ≤ ε)
    (htol : q₀ + M*ε ≤ q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i in l, Estimate (a i).T (v i) (P i) (f i) q θ θe L C :=
  uniform hq' hm hl hε htol hs hx hi hk hk'
    (hv.eventually_norm_le hr hθ hv₀) (hp.eventually_norm_le hr he hp₀)
    (ht.eventually_norm_le hr hq ht₀) hb hf

end Mark

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut
end
