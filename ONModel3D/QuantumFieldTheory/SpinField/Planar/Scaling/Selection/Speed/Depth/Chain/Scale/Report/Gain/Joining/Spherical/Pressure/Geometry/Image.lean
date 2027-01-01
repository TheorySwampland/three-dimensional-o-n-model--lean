module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry.Connected

/-! Child support connectivity ascends to the parent image.
A marked correction also has connected support in the child layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry


open Reference Finset Translation.Vacuum
open scoped Classical

variable {I J X : Type} {G : Gas I} {H : Gas X} {S : Finset I}
    {U : I → Finset X} {s t u : Finset X}

theorem single (x : X) : H.Connected {x} := by
  refine ⟨singleton_nonempty _,?_⟩
  rintro s t ⟨y,hy⟩ ⟨z,hz⟩ he ha
  have h₁ : y = x := mem_singleton.mp (show y ∈ ({x} : Finset X) by
    rw [he]; exact mem_union_left _ hy)
  have h₂ : z = x := mem_singleton.mp (show z ∈ ({x} : Finset X) by
    rw [he]; exact mem_union_right _ hz)
  subst y z
  exact ha x hy x hz (H.self _)

theorem image_connected (h : G.Connected S) {p : I → X}
    (hp : ∀ i j, G.clash i j → H.clash (p i) (p j)) : H.Connected (S.image p) := by
  rw [← biUnion_singleton]
  exact connected h (fun _ _ => single _) fun i _ j _ hij he =>
    he _ (mem_singleton_self _) _ (mem_singleton_self _) (hp i j hij)

theorem support {t : Finset (Finset X)} (hc : (blocks H).Connected t)
    (hh : ∀ i ∈ t, H.Connected i) : H.Connected (t.biUnion id) := by
  refine connected hc hh ?_
  intro i hi j _ hij ha
  rcases hij with rfl|he
  · obtain ⟨x,hx⟩ := (hh _ hi).1
    exact ha _ hx _ hx (H.self _)
  exact he ha

theorem region_connected {S : Finset (Finset X)} (hh : ∀ i ∈ S, H.Connected i)
    {i : Atom (Finset X)} (hi : i ∈ atoms (blocks H) S) :
    H.Connected (region id i) := by
  rcases i with i|t
  · exact hh i (inl_mem_disjSum.mp hi)
  obtain ⟨ht,hc⟩ := mem_filter.mp (inr_mem_disjSum.mp hi)
  exact support hc fun i hi => hh i (mem_powerset.mp ht hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry
end
