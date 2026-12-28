module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Support.Band

/-! For every included short tuple, the change to a cropped posterior
is controlled by one endpoint dependence of that crop. Both magnetic
probes belong to the erased exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Support

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open Mesh Posterior
open Mesh.Root (Trim)


variable {I J : Type} [Fintype I] [Fintype J]
    {b : Spacing} {h w : ℝ} {T : Grid.Table I} {U : Grid.Table J}
    {e : J ↪ I} {n : ℕ} {i : Fin n → J}

omit [Fintype I] [Fintype J] in
theorem tuple_inner (ht : Inside T b h) (he : Trim T U e (100*w))
    (hw : 8*h ≤ w) (hi : Grid.Included U w n i) (d : Fin n → Axis) :
    DependsOn (Cluster.tuple U.signal U.velocity i d)
      (inner b (U.pos U.root) w : Set Site) := by
  intro σ τ hs
  funext k
  obtain ⟨⟨hn, hr⟩, _, hd⟩ := hi
  have hx := hd k ⟨0,hn⟩
  rw [hr] at hx
  exact (ht.trim he).near hw ((Collision.norm_le_radius _).trans hx) (d k) hs

theorem variation (ν : Grid.Law) (ht : Inside T b h) (he : Trim T U e (100*w))
    (hp : 0 < w) (hw : 8*h ≤ w)
    (hs : ∀ j, Measurable (T.signal j)) (hv : ∀ i d c, Measurable (T.velocity i d c))
    (hi : Grid.Included U w n i) (d : Fin n → Axis) :
    Trim.variation T U e ν i d ≤ Height.Endpoint.tv ν U.signal
      (inner b (U.pos U.root) w) (exterior T b h (U.pos U.root) w) := by
  have hs' : ∀ j, Measurable (U.signal j) := by
    rintro ⟨j,c⟩
    rw [he.signal]
    exact hs _
  have hv' : ∀ i d c, Measurable (U.velocity i d c) := by
    intro j a c
    rw [he.velocity]
    exact hv _ _ _
  refine Trim.variation_le_tv ν e hs hs' hv' he.signal i d ?_ (tuple_inner ht he hw hi d)
    (fun _ hx c => ht.excluded he hp hw hx c)
  funext σ k c
  simp only [Cluster.tuple, record, he.signal, he.velocity, Function.comp_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Support
end
