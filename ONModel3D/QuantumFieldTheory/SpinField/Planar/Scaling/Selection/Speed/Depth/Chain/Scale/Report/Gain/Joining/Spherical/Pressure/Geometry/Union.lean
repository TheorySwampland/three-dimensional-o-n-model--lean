module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry.Image

/-! The second contact relation can be built from connected parent
placements without any separate support-closure assumption. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry


open Reference Finset Translation.Vacuum
open scoped Classical

variable {I J X : Type} {G : Gas I} {H : Gas X} {S : Finset I}
    {U : I → Finset X} {s t u : Finset X}

theorem merge (hh : ∀ i ∈ S, H.Connected (U i)) {t : Finset I}
    (ht : t ∈ Fusion.sets H S U) : H.Connected (t.biUnion U) := by
  obtain ⟨ht,hc⟩ := mem_filter.mp ht
  have hv (i : I) (hi : i ∈ t) := hh i (mem_powerset.mp ht hi)
  refine connected hc hv ?_
  intro i hi j _ he ha
  rcases he with rfl|he
  · obtain ⟨x,hx⟩ := (hv _ hi).1
    exact ha _ hx _ hx (H.self _)
  exact he ha

def register [Fintype X] (G : Gas I) (S : Finset I) (H : Gas X)
    (V : Finset J) (p : J → I) (P : J → Finset X)
    (hp : ∀ j ∈ V, p j ∈ S) (hc : ∀ j ∈ V, H.Connected (P j))
    (ht : ∀ i ∈ V, ∀ j ∈ V, G.clash (p i) (p j) → ¬ H.Apart (P i) (P j)) :
    Fusion.Registration G S H (pieces H univ) J where
  domain := V
  label := p
  site := P
  inside := hp
  place := ⟨fun j hj => (hc j hj).1,ht⟩
  support := fun _ he => mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),merge hc he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry
end
