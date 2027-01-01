module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Support.Cost

/-! Inject the activity at a single support. Every state is the
finite sum of its supported components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

namespace Canvas

variable {X : Type*} (c : Canvas X)
    (𝕜 : Type*) [NontriviallyNormedField 𝕜] (G : Finset X → Type*)
    [∀ s, NormedAddCommGroup (G s)] [∀ s, NormedSpace 𝕜 (G s)]

def inject (s : Finset X) : G s →L[𝕜] ↥(c.space 𝕜 G) :=
  if h : s ∈ c.live then
    (c.chart 𝕜 G).toContinuousLinearMap.comp
      (ContinuousLinearMap.single 𝕜 (fun i : ↥c.live => G i.val) ⟨s,h⟩)
  else 0

theorem at_inject (s : Finset X) (hs : s ∈ c.live) (v : G s) :
    c.atSet 𝕜 G s (c.inject 𝕜 G s v) = v := by
  rw [inject,dite_eq_left hs,ContinuousLinearMap.comp_apply]
  change c.atSet 𝕜 G s (c.chart 𝕜 G (Pi.single (⟨s,hs⟩ : ↥c.live) v)) = v
  rw [c.atSet_apply 𝕜 G _ _ hs,Pi.single_eq_same]

theorem at_other {s t : Finset X} (h : s ≠ t) (v : G t) :
    c.atSet 𝕜 G s (c.inject 𝕜 G t v) = 0 := by
  by_cases hs : s ∈ c.live
  · by_cases ht : t ∈ c.live
    · rw [inject,dite_eq_left ht,ContinuousLinearMap.comp_apply]
      change c.atSet 𝕜 G s (c.chart 𝕜 G (Pi.single (⟨t,ht⟩ : ↥c.live) v)) = 0
      rw [c.atSet_apply 𝕜 G _ _ hs,Pi.single_eq_of_ne]
      exact fun he => h (congrArg Subtype.val he)
    rw [inject,dite_eq_right ht]
    simp
  rw [atSet,dite_eq_right hs]
  rfl

theorem equal {u v : ↥(c.space 𝕜 G)} (h : ∀ s ∈ c.live, c.atSet 𝕜 G s u = c.atSet 𝕜 G s v) :
    u = v := by
  obtain ⟨x,rfl⟩ := (c.chart 𝕜 G).surjective u
  obtain ⟨y,rfl⟩ := (c.chart 𝕜 G).surjective v
  refine congrArg (c.chart 𝕜 G) (funext fun s => ?_)
  specialize h s.val s.property
  rwa [c.atSet_apply 𝕜 G _ _ s.property,c.atSet_apply 𝕜 G _ _ s.property] at h

theorem extract (v : ∀ s, G s) {s : Finset X} (hs : s ∈ c.live) :
    c.atSet 𝕜 G s (∑ t ∈ c.live, c.inject 𝕜 G t (v t)) = v s := by
  rw [map_sum,sum_eq_single_of_mem s hs,c.at_inject 𝕜 G s hs]
  exact fun t _ h => c.at_other 𝕜 G h.symm _

theorem assemble (v : ↥(c.space 𝕜 G)) :
    (∑ s ∈ c.live, c.inject 𝕜 G s (c.atSet 𝕜 G s v)) = v := by
  exact c.equal 𝕜 G fun _ hs => c.extract 𝕜 G (fun s => c.atSet 𝕜 G s v) hs

end Canvas

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
