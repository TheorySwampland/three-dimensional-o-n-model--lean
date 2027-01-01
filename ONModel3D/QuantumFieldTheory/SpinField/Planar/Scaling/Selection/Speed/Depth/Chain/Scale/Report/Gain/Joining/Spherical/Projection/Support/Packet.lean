module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Support.Unit

/-! An additive decoder supported on one component satisfies the
site-by-site aggregation inequality with constant one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

namespace Canvas

variable {X : Type*} [Fintype X] (c : Canvas X)
    (𝕜 : Type*) [NontriviallyNormedField 𝕜] (G : Finset X → Type*)
    [∀ s, NormedAddCommGroup (G s)] [∀ s, NormedSpace 𝕜 (G s)]

theorem from_support (s : Finset X) (hs : s ∈ c.live) (v : G s) :
    ‖v‖ ≤ ‖c.inject 𝕜 G s v‖ := by
  have h := (c.atSet 𝕜 G s).le_of_opNorm_le (c.coordinate 𝕜 G s) (c.inject 𝕜 G s v)
  rwa [at_inject _ _ _ _ hs,one_mul] at h

theorem inject_norm (s : Finset X) (hs : s ∈ c.live) (v : G s) :
    ‖c.inject 𝕜 G s v‖ = ‖v‖ := by
  refine le_antisymm ((c.family 𝕜 G).bound _ _ (norm_nonneg _) fun x => ?_)
    (c.from_support 𝕜 G s hs v)
  change ∑ t ∈ c.live with x ∈ t, ‖c.atSet 𝕜 G t (c.inject 𝕜 G s v)‖ ≤ _
  rw [sum_filter,sum_eq_single_of_mem s hs]
  · rw [c.at_inject 𝕜 G s hs]
    split
    · exact le_rfl
    exact norm_nonneg _
  intro t _ h
  rw [c.at_other 𝕜 G h,norm_zero,ite_self]

variable {A : Type*} [AddCommMonoid A]

def decode (Y : ∀ s, A →+ G s) (s : Finset X) : A →+ ↥(c.space 𝕜 G) :=
  (c.inject 𝕜 G s).toLinearMap.toAddMonoidHom.comp (Y s)

theorem by_site (Y : ∀ s, A →+ G s) :
    ∀ b ≥ (0:ℝ), ∀ v : Finset X → A,
      (∀ x : X, ∑ s ∈ c.live with x ∈ s, ‖c.decode 𝕜 G Y s (v s)‖ ≤ b) →
        ‖∑ s ∈ c.live, c.decode 𝕜 G Y s (v s)‖ ≤ b := by
  intro b hb v hv
  refine (c.family 𝕜 G).bound _ _ hb fun x => le_trans ?_ (hv x)
  refine sum_le_sum fun s hs => ?_
  have h := (mem_filter.mp hs).1
  change ‖c.atSet 𝕜 G s (∑ t ∈ c.live, c.inject 𝕜 G t (Y t (v t)))‖ ≤
    ‖c.inject 𝕜 G s (Y s (v s))‖
  rw [c.extract 𝕜 G (fun t => Y t (v t)) h]
  exact c.from_support 𝕜 G s h _

end Canvas

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
