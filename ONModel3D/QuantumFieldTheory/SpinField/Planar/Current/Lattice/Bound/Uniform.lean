module

public import ONModel3D.QuantumFieldTheory.Infrastructure.Foundation.FiniteDifference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Splitting.Diagonal

/-!
# From moving centers to uniform convergence on separated compact sets

A lattice function is evaluated in the cell of each physical point.
Limits along all moving centers are the same as uniform limits on every
compact set of distinct points. This applies along a sequence of spacings
and also along the filter of all small spacings.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound

open Critical Filter QFTInfra.Foundation
open Stress (position)
open Stress.Fixed Stress.Fixed.Construction
open scoped Topology Uniformity

variable {n : ℕ} {ι : Type*} {l : Filter ι} {a : ι → Spacing}
    {F : ι → (Fin n → Site) → ℝ} {g : Config 2 n → ℝ} {A : Set (Config 2 n)}
    {D : List (Fin n × Fin 3)}

theorem tendsto_cell {κ : Type*} {f : Filter κ} {b : κ → Spacing}
    (hb : Tendsto (fun k => (b k).val) f (𝓝 0)) {y : κ → Config 2 n} {q : Config 2 n}
    (hy : Tendsto y f (𝓝 q)) :
    Tendsto (fun k => position (b k) ∘ (Scaling.Collision.cell (b k) ∘ y k)) f (𝓝 q) :=
  Stencil.tendsto_config hb hy

/-- The two parameters of the spacing and the point can be selected
together. It suffices to find the limit on a further subsequence. -/
theorem uniform_of_subsequence [l.IsCountablyGenerated]
    (hc : ∀ β : ℕ → ι, Tendsto β atTop l → ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      Difference.Converges (a ∘ β ∘ φ) (F ∘ β ∘ φ) D 1 g)
    (ha : Tendsto (fun i => (a i).val) l (𝓝 0)) (hg : ContinuousOn g A)
    (hA : IsCompact A) (hi : ∀ x ∈ A, Function.Injective x) :
    TendstoUniformlyOn (fun i x => differences (a i) D (F i)
      (Scaling.Collision.cell (a i) ∘ x)) g l A := by
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hA,
    tendstoLocallyUniformlyOn_iff_filter]
  intro y hy
  rw [tendstoUniformlyOnFilter_iff_tendsto]
  have h₁ : Tendsto (fun q : ι × Config 2 n => g q.2) (l ×ˢ 𝓝[A] y) (𝓝 (g y)) :=
    (hg y hy).tendsto.comp tendsto_snd
  have h₂ : Tendsto (fun q : ι × Config 2 n => differences (a q.1) D (F q.1)
      (Scaling.Collision.cell (a q.1) ∘ q.2)) (l ×ˢ 𝓝[A] y) (𝓝 (g y)) := by
    refine tendsto_of_subseq_tendsto fun p hp => ?_
    have hf : Tendsto (Prod.fst ∘ p) atTop l := tendsto_fst.comp hp
    have hs : Tendsto (Prod.snd ∘ p) atTop (𝓝 y) :=
      (tendsto_nhdsWithin_iff.mp (tendsto_snd.comp hp)).1
    obtain ⟨φ, hφ, h⟩ := hc _ hf
    refine ⟨φ, ?_⟩
    have ht := h (fun k => Scaling.Collision.cell (a (p (φ k)).1) ∘ (p (φ k)).2) y (hi y hy)
      (tendsto_cell ((ha.comp hf).comp hφ) (hs.comp hφ))
    rwa [one_mul] at ht
  exact (h₁.prodMk_nhds h₂).mono_right (nhds_le_uniformity _)

/-- The definition of iterated forward differences agrees with the one
used for the stress tensor stencils. -/
theorem forwardDifferences_eq (b : Spacing) (I : List (Fin n × Fin 3))
    (f : (Fin n → Site) → ℝ) : forwardDifferences (d := 2) b.val I f = differences b I f := rfl

theorem partialDerivatives_eq (I : List (Fin n × Fin 3)) (f : Config 2 n → ℝ) :
    partialDerivatives I f = derivatives I f := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound
end
