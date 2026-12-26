module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Limit.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Top.Edge.Definition

/-! Properties of a charged table retained by arbitrary pointwise
limits, with different choices of labels on its two sides. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable

open Filter
open Removal (mark)
open scoped Topology

variable {I : Type} {F : Data I}

/-- Signed labels are independent. In particular the table need not
be invariant under exchanging positive and negative lists. -/
structure Result (F : Data I) : Prop where
  symmetric : Symmetric F
  halfPlane : HalfPlane (fun _ => True) F
  edge : ∀ a b p n, Top.Edge F a b p n
  nonneg : ∀ p n, 0 ≤ (F p n).re
  vacuum : F [] [] = 1
  remove : ∀ a p n, (F (a::p) n).re ≤
    mark (fun b m => (F [a] [b]).re * (F p m).re) n

theorem Result.of_tendsto {α : Type*} {L : Filter α} [L.NeBot] {A : α → Data I}
    (h : ∀ᶠ i in L, Result (A i))
    (ht : ∀ p n, Tendsto (fun i => A i p n) L (𝓝 (F p n))) : Result F where
  symmetric := Symmetric.of_tendsto (h.mono fun _ hi => hi.symmetric) ht
  halfPlane := HalfPlane.of_tendsto (h.mono fun _ hi => hi.halfPlane) (fun p n _ _ => ht p n)
  edge a b p n := Top.Edge.of_tendsto (h.mono fun _ hi => hi.edge a b p n) ht
  nonneg p n := ge_of_tendsto ((Complex.continuous_re.tendsto _).comp (ht p n))
    (h.mono fun _ hi => hi.nonneg p n)
  vacuum := tendsto_nhds_unique_of_eventuallyEq (ht [] []) tendsto_const_nhds
    (h.mono fun _ hi => hi.vacuum)
  remove a p n := by
    have hr (p n : List I) : Tendsto (fun i => (A i p n).re) L (𝓝 (F p n).re) :=
      (Complex.continuous_re.tendsto _).comp (ht p n)
    exact le_of_tendsto_of_tendsto (hr (a::p) n)
      (tendsto_finsetSum _ fun i _ => (hr [a] [n.get i]).mul (hr p (n.eraseIdx i.val)))
      (h.mono fun _ hi => hi.remove a p n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable
