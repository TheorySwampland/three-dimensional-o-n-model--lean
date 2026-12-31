module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Test.Limit

/-! A limit specified only on individual words determines a continuous
signed reading on the common space. Every test in the core is finite,
so the existence proof needs no choice of a completion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Test

open Filter Reference Meet Meet.Reading Finset
open scoped Topology

variable {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    {ι : Type*} {l : Filter ι} {u : ι → Dual A} {a : ℕ} {C : ℝ}

theorem pointwise
    (h : ∀ S x, ∃ c : ℝ, Tendsto (fun s => u s ((tests A).word S x)) l (𝓝 c))
    (f : Space A) : ∃ c : ℝ, Tendsto (fun s => u s f) l (𝓝 c) := by
  obtain ⟨n,hn⟩ := (eventually_finite f).exists
  choose c hc using h (cubes.box n)
  refine ⟨∑ x, restrict n f x * c x,?_⟩
  have ht := tendsto_finsetSum univ fun x _ => (hc x).const_mul (restrict n f x)
  refine ht.congr' (.of_forall fun s => ?_)
  conv_rhs => rw [← hn]
  simp only [finite,Tests.expand,map_sum,map_smul,smul_eq_mul]

theorem realize [l.NeBot] (hb : ∀ᶠ s in l, Spatial (u s) a C)
    (h : ∀ S x, ∃ c : ℝ, Tendsto (fun s => u s ((tests A).word S x)) l (𝓝 c)) :
    ∃ d : Dual A, Tendsto u l (𝓝 d) := by
  choose c hc using pointwise h
  let L : Space A →ₗ[ℝ] ℝ :=
    { toFun := c
      map_add' := fun f g => tendsto_nhds_unique (hc _) (by
        simp only [map_add]
        exact (hc f).add (hc g))
      map_smul' := fun b f => tendsto_nhds_unique (hc _) (by
        simp only [map_smul,RingHom.id_apply]
        exact (hc f).const_smul b) }
  have hL (f : Space A) : ‖L f‖ ≤ factor a * C * ‖f‖ := by
    refine le_of_tendsto (hc f).norm ?_
    filter_upwards [hb] with s hs
    exact ((u s).le_opNorm f).trans (mul_le_mul_of_nonneg_right hs.norm (norm_nonneg f))
  exact ⟨L.mkContinuous _ hL,limit hb fun S x => hc _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Test
end
