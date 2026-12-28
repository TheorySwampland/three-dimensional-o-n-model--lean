module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Support.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Support.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Distance

/-! The same endpoint estimate controls either orientation of an
isolated vertex. Separation depends only on physical positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Support

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open Mesh Posterior
open Mesh.Root (Trim)


variable {I : Type} [Fintype I] {T : Grid.Table I} {n : ℕ}
    {i : Fin n → I} {l k : Fin n} {b : Spacing} {h w δ : ℝ}

theorem Split.distance (hs : Split T w i l k δ)
    (ν : Grid.Law) (ht : Inside T b h) (hp : 0 < δ*w) (hw : 8*h ≤ δ*w)
    (hS : ∀ j, Measurable (T.signal j)) (hV : ∀ i d c, Measurable (T.velocity i d c))
    (d : Fin n → Axis) :
    Trim.distance T ν i d k ≤ Height.Endpoint.tv ν T.signal
      (inner b (T.pos (i l)) (δ*w)) (exterior T b h (T.pos (i l)) (δ*w)) := by
  rcases hs with ⟨hi, ho⟩ | ⟨ho, hi⟩
  · exact Height.Endpoint.tuple_le_tv ν hS hV i d k (ht.near hw hi (d k))
      (fun j hj => ht.far hp hw (by rw [← mul_assoc]; exact ho j hj) (d j))
  · rw [Height.Endpoint.tv_symm ν hS]
    exact Height.Endpoint.tuple_le_tv ν hS hV i d k
      (ht.far hp hw (by rw [← mul_assoc]; exact ho) (d k))
      (fun j hj => ht.near hw (hi j hj) (d j))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Support
end
